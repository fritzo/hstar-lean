module

public import Hstar.ABindPacking
import Hstar.BohmStrictness
import Mathlib.Data.List.Forall2
public import Hstar.ScopedExpr

/-! Nested sections for the simple recursive definition of A.

`sec 0 = λx k. k x` and `sec (n + 1) x y = sec n ⟨x, y⟩`. After `n`
fields the selector receives the payload and the fields as one pair
nested to the left. The stacks reading the payload and the fields use
only `I` and `K`. -/

@[expose] public section

namespace Hstar.ASimple

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open GenericABind

local infixl:75 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t

/-- `λs x y. s ⟨x, y⟩`. -/
def sectionStepBody : Expr (Fin 3) := .var 2 @@ (tm[.pair] @@ .var 1 @@ .var 0)

def sectionStep : Term := sectionStepBody.bindAll

theorem sectionStep_apply (s x y : Behavior) :
    app (app (app (Algebra.denote sectionStep) s) x) y = app s (Algebra.pair x y) := by
  have h := Expr.bindAll_apply sectionStepBody (Fin.cases y (Fin.cases x (Fin.cases s Fin.elim0)))
  exact h

/-- Sections of width `n`. -/
def sec : Nat → Behavior
  | 0 => continuation
  | n + 1 => app (Algebra.denote sectionStep) (sec n)

theorem sec_succ_apply (n : Nat) (x y : Behavior) :
    app (app (sec (n + 1)) x) y = app (sec n) (Algebra.pair x y) :=
  sectionStep_apply _ _ _

/-- The payload and its fields, paired to the left. -/
def nest (x : Behavior) (fields : List Behavior) : Behavior := fields.foldl Algebra.pair x

theorem sec_stack (n : Nat) (x k : Behavior) (fields tail : List Behavior)
    (h : fields.length = n) :
    applyList (app (sec n) x) (fields ++ k :: tail) = applyList (app k (nest x fields)) tail := by
  induction n generalizing x fields with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    change applyList (app (app continuation x) k) tail = _
    rw [continuation_apply]
    rfl
  | succ n ih =>
    cases fields with
    | nil => cases h
    | cons y ys =>
      change applyList (app (app (sec (n + 1)) x) y) (ys ++ k :: tail) = _
      rw [sec_succ_apply, ih _ _ (Nat.succ.inj h)]
      rfl

/-- The constant combinator as a behavior. -/
abbrev kk : Behavior := Algebra.denote .k

/-- The identity combinator as a behavior. -/
abbrev ii : Behavior := Algebra.denote .identity

theorem nest_concat (x y : Behavior) (fs : List Behavior) :
    nest x (fs ++ [y]) = Algebra.pair (nest x fs) y := by
  simp [nest, List.foldl_append]

theorem pair_kk (p y : Behavior) : app (Algebra.pair p y) kk = p := by
  rw [Behavior.pair_apply, k_apply]

theorem pair_kk_app (p y d : Behavior) : app (Algebra.pair p y) (app kk d) = app d y := by
  rw [Behavior.pair_apply, k_apply]

/-- Each `K` removes the last field. -/
theorem nest_peel (x : Behavior) (j : Nat) :
    ∀ (fs : List Behavior), j ≤ fs.length →
      applyList (nest x fs) (List.replicate j kk) = nest x (fs.take (fs.length - j)) := by
  induction j with
  | zero => intro fs _; simp [applyList]
  | succ j ih =>
    intro fs hj
    rcases List.eq_nil_or_concat fs with h | ⟨gs, y, rfl⟩
    · subst h
      simp at hj
    · rw [List.concat_eq_append] at hj ⊢
      have hg : j ≤ gs.length := by simp at hj; omega
      rw [List.replicate_succ, applyList, nest_concat, pair_kk, ih gs hg]
      congr 1
      rw [List.length_append, List.length_singleton, Nat.add_sub_add_right,
        List.take_append_of_le_length (by omega)]

/-- Arguments after the fields that read the payload. -/
def payloadTail (n : Nat) : List Behavior := ii :: List.replicate n kk

/-- Arguments after the fields that apply `d` to field `i`. -/
def fieldTail (n : Nat) (i : Fin n) (d : Behavior) : List Behavior :=
  ii :: (List.replicate (n - 1 - i.val) kk ++ app kk d :: List.replicate i.val kk)

def fieldPost (n : Nat) (i : Fin n) : List Behavior := List.replicate i.val kk

theorem sec_payload (n : Nat) (x : Behavior) (fields : List Behavior) (h : fields.length = n) :
    applyList (app (sec n) x) (fields ++ payloadTail n) = x := by
  rw [payloadTail, sec_stack n x _ fields _ h, Observation.Behavior.identity_apply, nest_peel x n fields (by omega),
    h, Nat.sub_self, List.take_zero]
  rfl

theorem sec_field (n : Nat) (i : Fin n) (d x : Behavior) (fields : List Behavior) (y : Behavior)
    (hlen : fields.length = n) (hy : fields[i.val]? = some y) :
    applyList (app (sec n) x) (fields ++ fieldTail n i d) = applyList (app d y) (fieldPost n i) := by
  have hi := i.isLt
  rw [fieldTail, sec_stack n x _ fields _ hlen, Observation.Behavior.identity_apply, applyList_append,
    nest_peel x _ fields (by omega)]
  have ht : fields.length - (n - 1 - i.val) = i.val + 1 := by omega
  rw [ht, List.take_add_one, hy, Option.toList_some, nest_concat, applyList, pair_kk_app]
  rfl

theorem sec_top (n : Nat) (x : Behavior) (xs : List Behavior) (h : xs[n]? = some TOP) :
    applyList (app (sec n) x) xs = TOP := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  have hs := sec_stack n x TOP (xs.take n) (xs.drop (n + 1)) (by simp [Nat.min_eq_left hlt.le])
  rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop, he, top_apply,
    applyList_top] at hs
  exact hs

theorem sec_bot (n : Nat) (x : Behavior) (xs : List Behavior) (h : xs[n]? = some ⊥) :
    applyList (app (sec n) x) xs = ⊥ := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  have hs := sec_stack n x ⊥ (xs.take n) (xs.drop (n + 1)) (by simp [Nat.min_eq_left hlt.le])
  rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop, he, bot_apply,
    applyList_bot] at hs
  exact hs

theorem fieldTail_mono (n : Nat) (i : Fin n) {d e : Behavior} (h : d ≤ e) :
    List.Forall₂ (· ≤ ·) (fieldTail n i d) (fieldTail n i e) := by
  have hr (l : List Behavior) : List.Forall₂ (· ≤ ·) l l :=
    List.forall₂_same.mpr (fun _ _ => le_rfl)
  exact .cons le_rfl (List.rel_append (hr _) (.cons (app_mono le_rfl h) (hr _)))

/-- The nested sections as a packing. It is not a global instance. -/
@[reducible] def packing : Packing where
  sec := sec
  payload := payloadTail
  fieldTail := fieldTail
  fieldPost := fieldPost
  sec_top x xs h := sec_top _ x xs h
  sec_bot x xs h := sec_bot _ x xs h
  sec_payload x fields h := sec_payload _ x fields h
  sec_field i d x fields y hlen hy := sec_field _ i d x fields y hlen hy
  fieldTail_mono i _ _ h := fieldTail_mono _ i h
  RejectTest := ArityTest
  rejectTest_safe h x := ArityTest.safe (fun x _ h => sec_bot _ x _ h) h x
  rejectTest_preservesJoin h := h.preservesJoin
  reject hk hn _ := ArityTest.reject (fun x _ h => sec_top _ x _ h) hk hn

end Hstar.ASimple
