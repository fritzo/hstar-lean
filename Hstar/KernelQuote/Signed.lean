module

public import Hstar.KernelQuote.Literal
public import Hstar.KernelQuote.Selection
import Hstar.KernelQuote.Separation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkSpelling

/-! # Negative comparisons on finite answer patterns -/

@[expose] public section
namespace Hstar.KernelQuote

local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work

/-! ## Two ordinary join equations for negative evidence -/

section
open Observation.Completion
open Reflection.Work
open Development

namespace Table

def distribute : Family := fun x =>
  ⟨[],.eq ((x 0).join (x 1) ▹ x 2) ((x 0 ▹ x 2).join (x 1 ▹ x 2))⟩

def emptyJoin := ground ⟨[],.eq (Term.bottom.join BOT) BOT⟩

def basis := Head.rules ++ [distribute,emptyJoin]

theorem basis_sound : Certified basis := by
  apply Head.certified.append
  refine certified_cons ?_ (certified_cons ?_ Reflection.Work.nil)
  · intro σ _
    simp only [distribute,Claim.True,DataTerms.value_app,join_value,Observation.Completion.sup_app]
  intro σ _
  simp only [emptyJoin,ground,Claim.True,join_value,sup_idem]

variable {s : Bundle} (i : basis ⊆ s)
include i

theorem head : Head.rules ⊆ s := fun _ h => i (List.mem_append_left _ h)

theorem join_step (x y z : Term) :
    Proves s (.eq (x.join y ▹ z) ((x ▹ z).join (y ▹ z))) :=
  .fire (i (List.mem_append_right _ (.head _))) (Spine.args x y z) (fun _ h => nomatch h)

theorem zero : Proves s (.eq (Term.bottom.join BOT) BOT) :=
  .fire (i (List.mem_append_right _ (.tail _ (.head _)))) (fun _ => BOT) (fun _ h => nomatch h)

theorem zero_args (xs : List Term) : Proves s (.eq (spine BOT xs) BOT) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact .trans (congruent (Head.bot (head i) x) xs) ih

theorem distribute_args (x y : Term) (xs : List Term) :
    Proves s (.eq (spine (x.join y) xs) ((spine x xs).join (spine y xs))) := by
  induction xs generalizing x y with
  | nil => exact .refl _
  | cons z xs ih => exact .trans (congruent (join_step i x y z) xs) (ih _ _)

theorem merge_zero {x y : Term} {xs : List Term}
    (a : Proves s (.eq (spine x xs) BOT)) (b : Proves s (.eq (spine y xs) BOT)) :
    Proves s (.eq (spine (merge x y) xs) BOT) := by
  unfold merge
  split
  · exact b
  split
  · exact a
  exact .trans (distribute_args i x y xs)
    (.trans (.ap (.ap (.refl Term.j) a) b) (zero i))

end Table
end

/-! ## Finite derivations of missing answers -/

section
open Observation.Completion
open Reflection.Work
open Development

namespace Table

variable {n : Nat} {s : Bundle} (i : basis ⊆ s)
include i

theorem dispatch_zero (p : Bits n) (xs : Fin n → Term) (tail : List Term)
    (h : ∀ k, p k = true → Proves s (.eq (spine (xs k) tail) BOT)) :
    Proves s (.eq (spine (dispatch (code p) xs) tail) BOT) := by
  suffices e : ∀ is : List (Fin n),
      Proves s (.eq (spine (choices p projection is) (List.ofFn xs ++ tail)) BOT) by
    simpa only [dispatch,code,spine,List.foldl_append] using e (List.finRange n)
  intro is
  induction is with
  | nil => exact zero_args i _
  | cons k is ih =>
    rw [choices]
    split
    · rename_i a
      refine merge_zero i ?_ ih
      have d := Spine.reduce (Head.basic (head i)) (projection_reduce k xs)
      simpa only [spine,List.foldl_append] using
        Proves.trans (congruent d tail) (h k a)
    exact ih

theorem read_zero (p : Bits n) (k : Fin n) (h : p k ≠ true) :
    Proves s (.eq (read (code p) k) BOT) := by
  unfold read
  apply dispatch_zero i p _ []
  intro l e
  rw [ite_eq_right (show l ≠ k from fun a => h (a ▸ e))]
  exact .refl _

omit i in
theorem feed_reduce (xs : List Term) (p : Term) :
    Reduces (feed xs ▹ p) (spine p xs) := by
  induction xs generalizing p with
  | nil => exact identity_apply _
  | cons x xs ih =>
    refine (Hstar.comp_apply _ _ _).trans ?_
    have r : Reduces (.s ▹ .identity ▹ (.k ▹ x) ▹ p) (p ▹ x) :=
      .head (.s _ _ _) ((identity_apply _).app (.single (.k _ _)))
    exact (r.app_right _).trans (ih _)

end Table
end

/-! ## A complete comparison with a linear program on the right -/

namespace Table
variable {n m : Nat}

open Development (spine)

/-- A disjunction of masks, one per active position. -/
def unionMap (v : Fin n → Bits m) : Term :=
  feed (List.ofFn fun k => code (v k))

theorem union_le (v : Fin n → Bits m) (p : Bits n) (z : Behavior) :
    val (unionMap v) ◇ val (code p) ≤ z ↔ ∀ k, p k = true → val (code (v k)) ≤ z := by
  rw [unionMap,feed_apply]
  exact dispatch_le p (fun k => code (v k)) z

theorem signed {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (v : Fin n → Bits m) (p : Bits n) (u : Term) (w : Bits m)
    (h : val u = val (code w)) :
    Proves s (.nle u (unionMap v ▹ code p)) ↔
      ∃ t, w t = true ∧ ∀ k, p k = true → v k t ≠ true := by
  constructor
  · intro d
    by_contra e
    apply d.sound j
    apply (Observation.Completion.embed_le_iff _ _).mpr
    change val u ≤ val (unionMap v) ◇ val (code p)
    rw [h,code_bound]
    intro t ht
    by_contra l
    apply e
    refine ⟨t,ht,fun k hk a => ?_⟩
    exact l ((code_bound (v k) _).mp ((union_le v p _).mp le_rfl k hk) t a)
  rintro ⟨t,ht,b⟩
  let xs := List.ofFn (fun k : Fin m => if k = t then Term.identity else BOT)
  have left : Proves s (.nle (spine u xs) BOT) := by
    rw [Head.exact (head i) j]
    change val (read u t) ≠ ⊥
    rw [read_equal _ h]
    exact (bit w _).mpr ht
  have right : Proves s (.eq (spine (unionMap v ▹ code p) xs) BOT) := by
    have g := Spine.reduce (Head.basic (head i))
      (feed_reduce (List.ofFn fun k => code (v k)) (code p))
    exact .trans (congruent g xs)
      (dispatch_zero i p (fun k => code (v k)) xs (fun k a => read_zero i _ t (b k a)))
  exact Spine.strip (Head.basic (head i)) xs (.nle left (.refl _) (.symm right))

end Table

/-! ## Every finite pattern set compiles to one ordinary negative comparison -/

namespace Table
variable {n m : Nat}

/-- One output projection per listed positive pattern. -/
def lower (a : Fin m → Bits n) := emit a projection (List.finRange m)

def excess (a : Fin m → Bits n) (k : Fin n) : Bits m := fun t => !(a t k)

def upper (a : Fin m → Bits n) := unionMap (excess a)

def fits (a : Fin m → Bits n) (p : Bits n) : Bits m :=
  fun t => (List.finRange n).all (fun k => !(a t k) || p k)

theorem fits_iff (a : Fin m → Bits n) (p : Bits n) (t : Fin m) :
    fits a p t = true ↔ Included (a t) p := by
  simp only [fits,List.all_eq_true,List.mem_finRange,true_implies,Included]
  apply forall_congr'
  intro k
  cases a t k <;> simp

theorem lower_value (a : Fin m → Bits n) (p : Bits n) :
    val (lower a) ◇ val (code p) = val (code (fits a p)) := by
  have h (z : Behavior) :
      val (lower a) ◇ val (code p) ≤ z ↔ val (code (fits a p)) ≤ z := by
    simp only [lower,emit_le,List.mem_finRange,true_implies,code_bound,fits_iff]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem pattern {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (a : Fin m → Bits n) (p : Bits n) :
    Proves s (.nle (lower a ▹ code p) (upper a ▹ code p)) ↔ ∃ t, a t = p := by
  rw [upper,signed i j (excess a) p (lower a ▹ code p) (fits a p) (lower_value a p)]
  simp only [fits_iff,excess]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨h,k⟩
    funext l
    have r := h l
    have u := k l
    cases e : a t l <;> cases d : p l <;> simp_all
  intro h
  simp [h,Included]

def compareList (l : List (Bits n)) (x : Term) : Claim :=
  .nle (lower l.get ▹ x) (upper l.get ▹ x)

theorem compareList_iff {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (l : List (Bits n)) (p : Bits n) : Proves s (compareList l (code p)) ↔ p ∈ l := by
  rw [compareList,pattern i j,List.mem_iff_get]

end Table

end Hstar.KernelQuote
