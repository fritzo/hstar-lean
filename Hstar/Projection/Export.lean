module

public import Hstar.Projection.Coherence

/-! # Removing logical tests from guarded program equalities

The short conclusion follows by specializing the logical tests at identity.
The equality concerns the two closed observations, including their guards.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Unified
open Reflection Work
open FirstOrder (Form)
local infixl:70 " ▹ " => Term.app

private theorem both_iff {p q : Term → Term → Claim} (h : both p q ⊆ bundle) (x y : Term) :
    Proves bundle (p x y) ↔ Proves bundle (q x y) := by
  let σ := fun i : ℕ => if i = 0 then x else y
  constructor
  · exact fun d => .fire (h (.head _)) σ (fun _ i => (List.mem_singleton.mp i).symm ▸ d)
  exact fun d => .fire (h (.tail _ (.head _))) σ (fun _ i => (List.mem_singleton.mp i).symm ▸ d)

theorem native_eq (x y : Term) :
    Proves bundle (truth (Flat.Spell.atom x y)) ↔ Proves bundle (.eq x y) :=
  both_iff (p := fun a b => truth (Flat.Spell.atom a b)) (q := Claim.eq) (fun _ i =>
    local_in (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_left _ i))))) x y

theorem native_le (x y : Term) :
    Proves bundle (truth (order x y)) ↔ Proves bundle (.le x y) :=
  both_iff (p := fun a b => truth (order a b)) (q := Claim.le) (fun _ i =>
    local_in (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ i))))) x y

theorem native_nle (x y : Term) :
    Proves bundle (truth (Flat.Spell.neg (order (.k ▹ x) (.k ▹ y)))) ↔
      Proves bundle (.nle x y) :=
  both_iff (p := fun a b => truth (Flat.Spell.neg (order (.k ▹ a) (.k ▹ b))))
    (q := Claim.nle) (fun _ i => local_in (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ i)))) x y

theorem logical (p : Form 0) :
    Proves bundle (truth (FirstOrder.Key.term p)) ↔ Proves bundle (FirstOrder.claim p) :=
  (valid_iff _).trans (FirstOrder.Key.derive_iff core_in p)

private def runId (x : Term) := Formal.pointwise (.k ▹ .identity) (.k ▹ x)

private theorem unbox (x : Term) : Proves bundle (.eq (runId x ▹ .k) x) := by
  apply equations core_in
  apply Delta.red.beta
  simp only [runId,Formal.pointwise,Audit.act,Algebra.s_apply,Algebra.k_apply,Algebra.identity_apply]

theorem shorten (q : Query) :
    Proves bundle (truth (FirstOrder.Key.term (tests q))) ↔
      Proves bundle (truth q.project) := by
  let x := q.inputs.close q.lhs
  let y := q.inputs.close q.rhs
  rw [logical,Query.project,native_eq]
  constructor
  · intro h
    let run (a : Term) : FirstOrder.Exp 0 := .ap (.lit .identity) (.lit a)
    have k : Proves bundle (FirstOrder.claim (.eq (run x) (run y))) := by
      apply FirstOrder.derive core_in h
      intro A _ o u
      simp only [tests,run,FirstOrder.Form.true,FirstOrder.Form.holds,
        FirstOrder.Form.holds_imp,FirstOrder.Exp.run] at u ⊢
      exact (u (o.const .identity) _ rfl).symm
    have j := (equality_exchange core_in (runId x) (runId y)).mp k
    exact .trans (.symm (unbox x)) (.trans (.ap j (.refl _)) (unbox y))
  intro h
  have k : Proves bundle (FirstOrder.claim (.eq (.lit x) (.lit y))) :=
    (equality_exchange core_in (.k ▹ x) (.k ▹ y)).mpr (.ap (.refl _) h)
  apply FirstOrder.derive core_in k
  intro A _ o u
  simp only [tests,FirstOrder.Form.true,FirstOrder.Form.holds,
    FirstOrder.Form.holds_imp,FirstOrder.Exp.run,x,y] at u ⊢
  intro a b i
  rwa [← u]

theorem short_sum : Proves bundle (truth sums.project) := (shorten sums).mp sum_tests


/-! ## What a pure assertion can see

Only the bottom literal occurs as a constant in an applied membership
formula. The unary actions and binary application are held fixed below.
-/

open FirstOrder FirstOrder.Applying
open DataTerms (value)
variable {A : Type}

def changeNames (o : Ops A) (f : Term → A) : Ops A := {o with const := f}

theorem compile_invariant (o : Ops A) {f : Term → A} (h : f .bottom = o.const .bottom)
    {n : ℕ} (p : Indexed.Rule n) (v : Fin (n + 1) → A) :
    (compile p).holds (changeNames o f) v ↔ (compile p).holds o v := by
  induction p with
  | eq => rfl
  | mem | entry =>
    simp only [compile,Applying.test,Form.holds,Exp.run,changeNames,h]
  | neg _ ih => exact not_congr (ih _)
  | meet _ _ i j => exact and_congr (i _) (j _)
  | all _ ih =>
    simp only [compile,Form.holds,Form.holds_imp,ih]
    rfl

theorem assertion_invariant (o : Ops A) {f : Term → A} (h : f .bottom = o.const .bottom)
    (p : Indexed.Rule 1) : (assertion p).true (changeNames o f) ↔ (assertion p).true o := by
  have c (l : List (Indexed.Rule 0)) (v : Fin 1 → A) :
      (conditions l).holds (changeNames o f) v ↔ (conditions l).holds o v := by
    induction l with
    | nil => rfl
    | cons r _ i => exact and_congr (compile_invariant o h r v) i
  simp only [assertion,Form.true,Form.holds_ex,Form.holds,c,compile_invariant o h]

/-- This obstruction is about first-order implication in arbitrary structures.
The actual completion continues to validate the computed equality. -/
theorem independent (p : Indexed.Rule 1) (d : Proves bundle (truth (Key.term (assertion p))))
    (q : Projection.Query) (a : q.inputs.close q.lhs ≠ q.inputs.close q.rhs)
    (b : q.inputs.close q.lhs ≠ .bottom) (c : q.inputs.close q.rhs ≠ .bottom) :
    ∃ o : Ops Completion, (assertion p).true o ∧ ¬ (tests q).true o := by
  let x := q.inputs.close q.lhs
  let y := q.inputs.close q.rhs
  let f (t : Term) := if t = x then value .k else if t = y then value (.k ▹ .identity) else value t
  have h : f .bottom = concrete.const .bottom := by
    simp only [f,x,y,Ne.symm b,Ne.symm c,↓reduceIte]
    rfl
  refine ⟨changeNames concrete f,(assertion_invariant concrete h p).mpr
    ((reading _).mp ((Projection.validity _).mp (d.sound certified))),?_⟩
  intro i
  simp only [tests,Form.true,Form.holds,Form.holds_imp,Exp.run] at i
  have j : app (value .identity) (f y) = app (value .identity) (f x) := i (value .identity) _ rfl
  rw [ScottData.vi,ScottData.vi] at j
  apply projections_ne
  simpa only [f,x,y,Ne.symm a,↓reduceIte] using j.symm

theorem sum_independent (p : Indexed.Rule 1) (d : Proves bundle (truth (Key.term (assertion p)))) :
    ∃ o : Ops Completion, (assertion p).true o ∧ ¬ (tests sums).true o :=
  independent p d sums (by decide) (by decide) (by decide)

end Hstar.Observation.Completion.Projection.Unified
