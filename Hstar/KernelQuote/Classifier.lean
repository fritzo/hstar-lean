module

public import Hstar.KernelQuote.Signed
import Hstar.KernelQuote.Separation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! # Recovering signed observations from one or two literals -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-! ## Exact information needed to recover any additional signed judgment -/

namespace Table
variable {n m : Nat}

variable {α : Type} (p : α → Bits n) (P : α → Prop)

/-- A signed comparison can read an arbitrary property constant on each fiber. -/
theorem signed_criterion {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    (∃ f g : Term, ∀ x, Proves s (.nle (f ▹ code (p x)) (g ▹ code (p x))) ↔ P x) ↔
    (∀ x y, p x = p y → P x → P y) := by
  classical
  constructor
  · rintro ⟨f,g,e⟩ x y d
    rw [← e,← e,d]
    exact id
  intro h
  let S : Set (Bits n) := {u | ∃ x, p x = u ∧ P x}
  let l := S.toFinite.toFinset.toList
  refine ⟨lower l.get,upper l.get,fun x => ?_⟩
  rw [pattern i j,← List.mem_iff_get]
  simp only [l,Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq]
  exact ⟨fun ⟨y,e,k⟩ => h y x e k,fun k => ⟨x,rfl,k⟩⟩

/-- The negation of a chosen bit has a signed test even on the full cube. -/
theorem absent {s : Bundle} (i : basis ⊆ s) (j : Certified s) (k : Fin n) :
    ∃ f g : Term, ∀ x : Bits n,
      Proves s (.nle (f ▹ code x) (g ▹ code x)) ↔ x k = false :=
  (signed_criterion (fun x : Bits n => x) (fun x => x k = false) i j).mpr
    (by intro x y h; rw [h]; exact id)

/-- No test for convergence alone can implement that same query. -/
theorem not_positive {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (k : Fin n) :
    ¬ ∃ f : Term, ∀ x : Bits n, Proves s (.nle (f ▹ code x) BOT) ↔ x k = false := by
  intro h
  have a := (additional (fun x : Bits n => x) i j (fun x => x k = false)).mp h
  exact Bool.noConfusion (a (fun _ => false) (fun _ => true) (fun _ _ => rfl) rfl)

end Table

/-! ## Factor a finite binary test into two positive inputs and two excess masks -/

namespace Table
variable {n m : Nat}

variable {r : Nat} (a : Fin r → Bits n) (b : Fin r → Bits m)

/-- A common index ties the two required subsets together. -/
def both := emit a (fun t => guard (b t) (projection t)) (List.finRange r)

theorem both_le (p : Bits n) (q : Bits m) (z : Behavior) :
    val (both a b) ◇ val (code p) ◇ val (code q) ≤ z ↔
      ∀ t, Included (a t) p → Included (b t) q → val (projection t) ≤ z := by
  suffices h : ∀ ts : List (Fin r),
      val (emit a (fun t => guard (b t) (projection t)) ts) ◇ val (code p) ◇ val (code q) ≤ z ↔
      ∀ t ∈ ts, Included (a t) p → Included (b t) q → val (projection t) ≤ z by
    simpa only [both,List.mem_finRange,true_implies] using h (List.finRange r)
  intro ts
  induction ts with
  | nil => simp [emit,denote_bottom,bot_apply]
  | cons t ts ih =>
    simp only [emit,merge_value,sup_app,sup_le_iff,ih,List.forall_mem_cons]
    apply and_congr_left'
    by_cases k : Included (a t) p
    · have e : val (guard (a t) (guard (b t) (projection t))) ◇ val (code p) =
          val (guard (b t) (projection t)) := by
        unfold guard
        apply gate_on
        simpa [Included] using k
      rw [e,guard_le]
      simp [k]
    have e : val (guard (a t) (guard (b t) (projection t))) ◇ val (code p) = ⊥ := by
      unfold guard
      apply gate_off
      simpa [Included] using k
    rw [e,bot_apply]
    simp [k]

theorem both_value (p : Bits n) (q : Bits m) :
    val (both a b ▹ code p ▹ code q) =
      val (code fun t => fits a p t && fits b q t) := by
  have h (z : Behavior) :
      val (both a b) ◇ val (code p) ◇ val (code q) ≤ z ↔
        val (code fun t => fits a p t && fits b q t) ≤ z := by
    simp only [both_le,code_bound,Bool.and_eq_true,fits_iff,and_imp]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem upper_hit (p : Bits n) (t : Fin r) (h : ¬ Included p (a t)) :
    val (projection t) ≤ val (upper a ▹ code p) := by
  by_contra e
  apply h
  intro k hk
  by_contra d
  have j := (union_le (excess a) p _).mp le_rfl k hk
  exact e ((code_bound _ _).mp j t (by simp [excess,d]))

theorem upper_miss {s : Bundle} (i : basis ⊆ s) (t : Fin r) :
    Proves s (.eq (read (upper a ▹ code (a t)) t) BOT) := by
  let xs := List.ofFn (fun k : Fin r => if k = t then Term.identity else BOT)
  have g := Spine.reduce (Head.basic (head i))
    (feed_reduce (List.ofFn fun k => code (excess a k)) (code (a t)))
  exact .trans (congruent g xs) (dispatch_zero i _ (fun k => code (excess a k)) xs
    (fun k h => read_zero i _ t (by simp [excess,h])))

end Table

/-! ## One Horn comparison decides membership of a pair of literal patterns -/

namespace Table
variable {n m : Nat}

open Development (spine)

theorem both_included {x y : Bits n} (a : Included x y) (b : Included y x) :
    x = y := (meaning x y).mp (le_antisymm ((order _ _).mpr a) ((order _ _).mpr b))

variable {r : Nat} (a : Fin r → Bits n) (b : Fin r → Bits m)

def query (x y : Term) : Claim :=
  .nle (both a b ▹ x ▹ y) ((upper a ▹ x).join (upper b ▹ y))

theorem binary {s : Bundle} (i : basis ⊆ s) (j : Certified s) (p : Bits n) (q : Bits m) :
    Proves s (query a b (code p) (code q)) ↔ ∃ t, a t = p ∧ b t = q := by
  constructor
  · intro d
    by_contra k
    apply d.sound j
    apply (Observation.Completion.embed_le_iff _ _).mpr
    change val (both a b) ◇ val (code p) ◇ val (code q) ≤
      val ((upper a ▹ code p).join (upper b ▹ code q))
    rw [both_le]
    intro t l r
    have e (f g : Term) : val (f.join g) = val f ⊔ val g := j_apply _ _
    rw [e]
    by_cases h : Included p (a t)
    · have z : ¬ Included q (b t) :=
        fun u => k ⟨t,both_included l h,both_included r u⟩
      exact le_sup_of_le_right (upper_hit b q t z)
    exact le_sup_of_le_left (upper_hit a p t h)
  rintro ⟨t,rfl,rfl⟩
  let xs := List.ofFn (fun k : Fin r => if k = t then Term.identity else BOT)
  have l : Proves s (.nle (read (both a b ▹ code (a t) ▹ code (b t)) t) BOT) := by
    rw [Head.exact (head i) j,read_equal _ (both_value ..),bit]
    simp [fits_iff,Included]
  have z := Proves.trans (distribute_args i (upper a ▹ code (a t)) (upper b ▹ code (b t)) xs)
      (.trans (.ap (.ap (.refl Term.j) (upper_miss a i t)) (upper_miss b i t)) (zero i))
  exact Spine.strip (Head.basic (head i)) xs (.nle l (.refl _) (.symm z))

end Table

/-! ## A binary criterion for erasing both sides of a judgment -/

namespace Table
variable {n m : Nat}

/-- Parameters of a comparison, represented entirely by three closed programs. -/
structure Classifier where
  f : Term
  g : Term
  h : Term

def Classifier.ask (c : Classifier) (x y : Term) : Claim :=
  .nle (c.f ▹ x ▹ y) ((c.g ▹ x).join (c.h ▹ y))

def classifier (l : List (Bits n × Bits m)) : Classifier :=
  let a := fun i => (l.get i).1
  let b := fun i => (l.get i).2
  ⟨both a b, upper a, upper b⟩

variable {s : Bundle} (i : basis ⊆ s) (j : Certified s)
include i j

theorem classified (l : List (Bits n × Bits m)) (x : Bits n) (y : Bits m) :
    Proves s ((classifier l).ask (code x) (code y)) ↔ (x,y) ∈ l := by
  rw [List.mem_iff_get]
  simp only [Prod.ext_iff]
  exact binary (fun k => (l.get k).1) (fun k => (l.get k).2) i j x y

theorem recover {α β : Type} (p : α → Bits n) (q : β → Bits m) (R : α → β → Prop) :
    (∃ c : Classifier, ∀ x y, Proves s (c.ask (code (p x)) (code (q y))) ↔ R x y) ↔
    (∀ x y u v, p x = p u → q y = q v → R x y → R u v) := by
  classical
  constructor
  · rintro ⟨c,e⟩ x y u v a b
    rw [← e,← e,a,b]
    exact id
  intro h
  let S : Set (Bits n × Bits m) := {z | ∃ x y, (p x,q y) = z ∧ R x y}
  refine ⟨classifier S.toFinite.toFinset.toList,fun x y => ?_⟩
  rw [classified i j]
  simp only [Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq,Prod.mk.injEq]
  exact ⟨fun ⟨u,v,⟨a,b⟩,e⟩ => h u v x y a b e,fun e => ⟨x,y,⟨rfl,rfl⟩,e⟩⟩

end Table

end Hstar.KernelQuote
