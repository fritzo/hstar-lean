module

public import Hstar.ASimplePacking
public import Hstar.AConstructorProbes
import Hstar.StrictPairCompleteness
import Mathlib.Data.List.OfFn

/-! A simple recursive definition of A.

```text
A = Y λa. ⟨λu. u I ⊔ DIV (u ⊥), λx k. k x⟩
        ⊔ a (λr s. ⟨λu. r (u TOP) K ⊔ a (λr' s'. r (u (s' ⊥)) (K r')), λx y. s ⟨x, y⟩⟩)
```

The seed is the type-raising pair with an arity test. Widening a pair
stores one more argument in the section's payload. The widened retraction
reads the payload with TOP in the new field, and checks with a fresh
pair from `a` that the new field forwards its marker. -/

@[expose] public section

namespace Hstar.ASimple

open Observation (Behavior Completion Code)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open GenericABind
open ABindFieldBoxes (arityTest arityTest_apply)
open AConstructor (fields app_eq_bot_of_embed_le_A A_le_embed_of_packed)

local infixl:75 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t
local notation "v0" => Expr.var 0
local notation "v1" => Expr.var 1
local notation "v2" => Expr.var 2
local notation "v3" => Expr.var 3

/-! ### The program -/

/-- `λu. u I ⊔ DIV (u ⊥)`. -/
def baseRetractBody : Expr (Fin 1) :=
  tm[.j] @@ (v0 @@ tm[.identity]) @@ (tm[.div] @@ (v0 @@ tm[.bottom]))

def baseRetractTerm : Term := baseRetractBody.bindAll

def baseRetract : Behavior := Algebra.denote baseRetractTerm

theorem baseRetract_apply (u : Behavior) :
    app baseRetract u = app u ii ⊔ app div (app u ⊥) := by
  have h := Expr.bindAll_apply baseRetractBody (Fin.cases u Fin.elim0)
  change app baseRetract u = app (app (Algebra.denote .j) (app u ii))
    (app (Algebra.denote .div) (app u (Algebra.denote .bottom))) at h
  rw [h, Behavior.j_apply, denote_div, denote_bottom]

/-- `λr u r' s'. r (u (s' ⊥)) (K r')`. -/
def checkBody : Expr (Fin 4) := v3 @@ (v2 @@ (v0 @@ tm[.bottom])) @@ (tm[.k] @@ v1)

def checkTerm : Term := checkBody.bindAll

theorem check_apply (r u r' s' : Behavior) :
    app (app (app (app (Algebra.denote checkTerm) r) u) r') s' =
      app (app r (app u (app s' ⊥))) (app kk r') := by
  have h := Expr.bindAll_apply checkBody
    (Fin.cases s' (Fin.cases r' (Fin.cases u (Fin.cases r Fin.elim0))))
  change app (app (app (app (Algebra.denote checkTerm) r) u) r') s' =
    app (app r (app u (app s' (Algebra.denote .bottom)))) (app kk r') at h
  rw [h, denote_bottom]

/-- `λa r u. r (u TOP) K ⊔ a (check r u)`. -/
def retractStepBody : Expr (Fin 3) :=
  tm[.j] @@ (v1 @@ (v0 @@ tm[.top]) @@ tm[.k]) @@ (v2 @@ (tm[checkTerm] @@ v1 @@ v0))

def retractStepTerm : Term := retractStepBody.bindAll

theorem retractStep_apply (a r u : Behavior) :
    app (app (app (Algebra.denote retractStepTerm) a) r) u =
      app (app r (app u TOP)) kk ⊔ app a (app (app (Algebra.denote checkTerm) r) u) := by
  have h := Expr.bindAll_apply retractStepBody (Fin.cases u (Fin.cases r (Fin.cases a Fin.elim0)))
  change app (app (app (Algebra.denote retractStepTerm) a) r) u =
    app (app (Algebra.denote .j) (app (app r (app u (Algebra.denote .top))) kk))
    (app a (app (app (Algebra.denote checkTerm) r) u)) at h
  rw [h, Behavior.j_apply, denote_top]

/-- `λa r s. ⟨retractStep a r, sectionStep s⟩`. -/
def widenBody : Expr (Fin 3) :=
  tm[.pair] @@ (tm[retractStepTerm] @@ v2 @@ v1) @@ (tm[sectionStep] @@ v0)

def widenTerm : Term := widenBody.bindAll

theorem widen_apply (a r s : Behavior) :
    app (app (app (Algebra.denote widenTerm) a) r) s =
      Algebra.pair (app (app (Algebra.denote retractStepTerm) a) r)
        (app (Algebra.denote sectionStep) s) := by
  have h := Expr.bindAll_apply widenBody (Fin.cases s (Fin.cases r (Fin.cases a Fin.elim0)))
  exact h

/-- `λa. ⟨baseRetract, λx k. k x⟩ ⊔ a (widen a)`. -/
def operatorBody : Expr (Fin 1) :=
  tm[.j] @@ (tm[.pair] @@ tm[baseRetractTerm] @@ tm[.continuation]) @@
    (v0 @@ (tm[widenTerm] @@ v0))

def operatorTerm : Term := operatorBody.bindAll

def operator : Behavior := Algebra.denote operatorTerm

theorem operator_apply (a : Behavior) :
    app operator a = Algebra.pair baseRetract continuation ⊔
      app a (app (Algebra.denote widenTerm) a) := by
  have h := Expr.bindAll_apply operatorBody (Fin.cases a Fin.elim0)
  change app operator a = app (app (Algebra.denote .j) (Algebra.pair baseRetract continuation))
    (app a (app (Algebra.denote widenTerm) a)) at h
  rw [h, Behavior.j_apply]

/-- The simple recursive A, the least fixed point of `operator`. -/
def term : Term := .app .leastFixedPoint operatorTerm

theorem denote_term : (Algebra.denote term : Behavior) = fixed operator := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote operatorTerm) = _
  exact leastFixedPoint_apply _

/-! ### Retractions of each width -/

/-- The retraction paired with `sec n`, built from a fixed `a`. -/
def retract (a : Behavior) : Nat → Behavior
  | 0 => baseRetract
  | n + 1 => app (app (Algebra.denote retractStepTerm) a) (retract a n)

theorem retract_succ_apply (a : Behavior) (n : Nat) (u : Behavior) :
    app (retract a (n + 1)) u = app (app (retract a n) (app u TOP)) kk ⊔
      app a (app (app (Algebra.denote checkTerm) (retract a n)) u) :=
  retractStep_apply _ _ _

private theorem applyList_snoc (f x : Behavior) (xs : List Behavior) :
    applyList f (xs ++ [x]) = app (applyList f xs) x := by
  rw [applyList_append]
  rfl

private theorem div_app (y z : Behavior) : app (app div y) z = app div y := by
  by_cases hy : y = ⊥
  · rw [hy, div_bot, bot_apply]
  · rw [div_eq_top_of_ne_bot hy, top_apply]

theorem fields_zero {n : Nat} (v : Behavior) :
    fields (0 : Fin (n + 1)) v = v :: List.replicate n TOP := by
  simp [fields, List.ofFn_succ, Fin.succ_ne_zero]

theorem fields_succ {n : Nat} (j : Fin n) (v : Behavior) :
    fields j.succ v = TOP :: fields j v := by
  simp [fields, List.ofFn_succ, (Fin.succ_ne_zero j).symm]

theorem fieldTail_zero (n : Nat) (d : Behavior) :
    fieldTail (n + 1) 0 d = ii :: (List.replicate n kk ++ [app kk d]) := by
  simp [fieldTail]

theorem fieldTail_succ (n : Nat) (j : Fin n) (d : Behavior) :
    fieldTail (n + 1) j.succ d = fieldTail n j d ++ [kk] := by
  have hj := j.isLt
  simp only [fieldTail, Fin.val_succ, List.cons_append, List.append_assoc, List.cons_append,
    List.replicate_succ']
  congr 3
  omega

section bounds

variable {a : Behavior}

/-- The decoder reads the payload with TOP in every field. -/
theorem decode_le (n : Nat) (u : Behavior) :
    applyList u (List.replicate n TOP ++ payloadTail n) ≤ app (retract a n) u := by
  induction n generalizing u with
  | zero =>
    change app u ii ≤ app baseRetract u
    rw [baseRetract_apply]
    exact le_sup_left
  | succ n ih =>
    rw [retract_succ_apply]
    refine le_trans (le_of_eq ?_) (le_sup_of_le_left (app_mono (ih (app u TOP)) le_rfl))
    rw [payloadTail, payloadTail, List.replicate_succ, List.replicate_succ', List.cons_append,
      applyList, ← applyList_snoc]
    simp only [List.append_assoc, List.cons_append]

/-- A BOT selector after TOP fields is the arity test. -/
theorem arity_le (n : Nat) (u : Behavior) :
    app div (app (applyList u (List.replicate n TOP)) ⊥) ≤ app (retract a n) u := by
  induction n generalizing u with
  | zero =>
    change app div (app u ⊥) ≤ app baseRetract u
    rw [baseRetract_apply]
    exact le_sup_right
  | succ n ih =>
    rw [retract_succ_apply]
    refine le_trans (le_of_eq ?_) (le_sup_of_le_left (app_mono (ih (app u TOP)) le_rfl))
    rw [div_app, List.replicate_succ, applyList]

/-- Each field is checked by every pair of `a` from this family. -/
theorem field_le (hpair : ∀ n, Algebra.pair (retract a n) (sec n) ≤ a) (m : Nat) :
    ∀ (n : Nat) (i : Fin n) (u : Behavior),
      applyList u (fields i (app (sec m) ⊥) ++ fieldTail n i (retract a m)) ≤
        app (retract a n) u := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i u
    rw [retract_succ_apply]
    cases i using Fin.cases with
    | zero =>
      refine le_sup_of_le_right ?_
      have hp := app_mono (hpair m)
        (le_rfl : app (app (Algebra.denote checkTerm) (retract a n)) u ≤ _)
      rw [Behavior.pair_apply, check_apply] at hp
      refine le_trans ?_ hp
      refine le_trans (le_of_eq ?_) (app_mono (decode_le n (app u (app (sec m) ⊥))) le_rfl)
      rw [fields_zero, fieldTail_zero, List.cons_append, applyList, payloadTail,
        ← applyList_snoc]
      simp only [List.append_assoc, List.cons_append]
    | succ j =>
      refine le_sup_of_le_left ?_
      refine le_trans (le_of_eq ?_) (app_mono (ih j (app u TOP)) le_rfl)
      rw [fields_succ, fieldTail_succ, List.cons_append, applyList, ← applyList_snoc,
        List.append_assoc]

end bounds

/-! ### Soundness -/

theorem base_admissible : Algebra.Admissible baseRetract continuation := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app baseRetract (app continuation x) ≤ x
  rw [baseRetract_apply, continuation_apply, continuation_apply, Observation.Behavior.identity_apply,
    bot_apply, div_bot, sup_bot_eq]

theorem widen_admissible {b r s : Behavior} (hb : Completion.embed b ≤ Completion.A)
    (hrs : Algebra.Admissible r s) :
    Algebra.Admissible (app (app (Algebra.denote retractStepTerm) b) r)
      (app (Algebra.denote sectionStep) s) := by
  have hr := (Algebra.admissible_iff r s).mp hrs
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app (app (app (Algebra.denote retractStepTerm) b) r)
    (app (app (Algebra.denote sectionStep) s) x) ≤ x
  rw [retractStep_apply]
  apply sup_le
  · rw [sectionStep_apply]
    refine le_trans (app_mono (hr _) le_rfl) (le_of_eq ?_)
    exact pair_kk x TOP
  · rw [app_eq_bot_of_embed_le_A hb]
    · exact bot_le
    intro r' s' hrs'
    apply le_antisymm _ bot_le
    rw [check_apply, sectionStep_apply]
    refine le_trans (app_mono (hr _) le_rfl) ?_
    rw [pair_kk_app]
    exact (Algebra.admissible_iff r' s').mp hrs' ⊥

private theorem embed_pair_le_A {r s : Behavior} (h : Algebra.Admissible r s) :
    Completion.embed (Algebra.pair r s) ≤ Completion.A := by
  intro args hargs
  exact (Completion.mem_A args).mpr ⟨r, s, h, hargs⟩

theorem embed_operator_le_A {b : Behavior} (hb : Completion.embed b ≤ Completion.A) :
    Completion.embed (app operator b) ≤ Completion.A := by
  rw [operator_apply, Completion.embed_sup]
  refine sup_le (embed_pair_le_A base_admissible) ?_
  intro args hargs
  obtain ⟨c, hc⟩ : ∃ c : Code, ofCode c = app (Algebra.denote widenTerm) b := by
    obtain ⟨t, ht⟩ := exists_term (app (Algebra.denote widenTerm) b)
    exact ⟨_, (Behavior.denote_eq t).symm.trans ht⟩
  have hb' : (c :: args) ∈ b.traces := by
    apply (trace_iff_applyList_ne_bot _ _).mpr
    have h := (trace_iff_applyList_ne_bot _ _).mp hargs
    simpa only [List.map_cons, applyList, hc] using h
  obtain ⟨r, s, hrs, hpair⟩ := (Completion.mem_A _).mp (hb hb')
  apply (Completion.mem_A _).mpr
  refine ⟨_, _, widen_admissible hb hrs, ?_⟩
  apply (trace_iff_applyList_ne_bot _ _).mpr
  have h := (trace_iff_applyList_ne_bot _ _).mp hpair
  simpa only [List.map_cons, applyList, hc, Behavior.pair_apply, widen_apply] using h

theorem embed_fixed_le_A : Completion.embed (fixed operator) ≤ Completion.A := by
  apply (Completion.embed_fixed_le_iff _ _).mpr
  intro k
  induction k with
  | zero => exact Completion.embed_bot_le _
  | succ k ih => exact embed_operator_le_A ih

/-! ### Completeness -/

theorem pair_le_fixed (n : Nat) :
    Algebra.pair (retract (fixed operator) n) (sec n) ≤ fixed operator := by
  induction n with
  | zero =>
    rw [fixed_unfold operator, operator_apply]
    exact le_sup_left
  | succ n ih =>
    conv_rhs => rw [fixed_unfold operator, operator_apply]
    refine le_sup_of_le_right ?_
    refine le_trans (le_of_eq ?_) (app_mono ih le_rfl)
    rw [Behavior.pair_apply, widen_apply]
    rfl

attribute [local instance] packing in
theorem A_le_embed_fixed : Completion.A ≤ Completion.embed (fixed operator) := by
  apply A_le_embed_of_packed (retract (fixed operator)) (fun n _ => pair_le_fixed n)
  · intro n _
    apply Algebra.le_of_app_le
    intro u
    change app (Packing.decode n) u ≤ app (retract _ n) u
    rw [Packing.decode_apply]
    exact decode_le n u
  · refine fun n d _ => AConstructor.arityReject_le (fun n => ?_) n d
    apply Algebra.le_of_app_le
    intro u
    change app (arityTest n) u ≤ app (retract _ n) u
    rw [arityTest_apply]
    exact arity_le n u
  · intro n m i _
    apply Algebra.le_of_app_le
    intro u
    change app (stackMap _) u ≤ app (retract _ n) u
    rw [stackMap_apply]
    exact field_le pair_le_fixed m n i u

/-- The simple recursive term denotes the specified completed supremum. -/
theorem term_eq_A : Completion.embed (Algebra.denote term) = Completion.A := by
  rw [denote_term]
  exact le_antisymm embed_fixed_le_A A_le_embed_fixed

end Hstar.ASimple
