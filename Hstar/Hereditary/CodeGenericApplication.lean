module

public import Hstar.Hereditary.CodeCombinators
import Hstar.GenericABind.OpenUnit
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.FullAdequacy
import Hstar.CastComposition

/-!
# The application rule for finitely many bound type variables

For every code with finitely many independently bound type variables and
with `any` at either polarity, applying a fixed point at `a -> b` to a
fixed point at `a` gives a fixed point at `b` (`codeRaw_fixed_app_all`).

Give each bound variable its own generic retraction and section. Each
generic pair satisfies the unit of a Galois insertion in contextual
order. The unit lifts through arrows (`GenericCast.unit_le`). The generic
section of the domain therefore moves each fixed argument up
(`GenericCast.le_section`), and the generic retraction of the codomain
sends the application below itself (`GenericCast.retract_app_le`).
The application has no live names, so this contextual bound holds under
every admissible assignment to the generic pairs
(`GenericABind.Less.semanticLess_of_nameBound_zero`). The head rule
`codeRaw_head_le_iff` then gives the bound for the cast.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open GenericABind

namespace GenericCast

/-- `x -> y` as a term. -/
def arrE {n : Nat} (x y : GenericABind.Expr n) : GenericABind.Expr n :=
  ((GenericABind.Expr.code (.ofTerm .typeArrow)).app x).app y

private theorem denote_arrE {n : Nat} (x y : GenericABind.Expr n)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (arrE x y).denote atoms env = TypeConstruction.arrow (x.denote atoms env) (y.denote atoms env) := by
  simp only [arrE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
  rfl

/-- `f o g` as a term. -/
def compE {n : Nat} (f g : GenericABind.Expr n) : GenericABind.Expr n :=
  ((GenericABind.Expr.code (.ofTerm .b)).app f).app g

/-- The identity as a code. -/
def iE : GenericABind.Expr 0 := .code (.ofTerm .identity)

/-- The retraction and section of a code with one generic pair per bound atom. -/
def pairE {n : Nat} : Code n → GenericABind.Expr 0 × GenericABind.Expr 0
  | .atom none => (iE, iE)
  | .atom (some i) => (.atom (.retract i), .atom (.sec i))
  | .arrow a b =>
    (arrE (pairE a).2 (pairE b).1, arrE (pairE a).1 (pairE b).2)

private def livePairs {n : Nat} (atoms : Atom → Behavior) (i : Fin n) : PairData :=
  (atoms (.retract i), atoms (.sec i))

private theorem denote_pairE {n : Nat} (t : Code n) (atoms : Atom → Behavior) (env : Fin 0 → Behavior) :
    (pairE t).1.denote atoms env = (probePair (extendAssign (livePairs atoms)) t).1 ∧
      (pairE t).2.denote atoms env = (probePair (extendAssign (livePairs atoms)) t).2 := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      simp only [pairE, iE, GenericABind.Expr.denote_code, ← Behavior.denote_eq,
        probePair, extendAssign_none, and_self]
    | some i => exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [pairE, denote_arrE, ha.1, ha.2, hb.1, hb.2]
    constructor <;> apply ext <;> intro f <;> apply ext <;> intro x
    · rw [TypeConstruction.arrow_apply, probe_retract_at]
    · rw [TypeConstruction.arrow_apply, probe_section_at]

/-- The identity as a lambda term. -/
abbrev idE : GenericABind.Expr 0 := .lam (.var 0)

private theorem eqv {t u : GenericABind.Expr 0} (h : ∀ atoms env, t.denote atoms env = u.denote atoms env) :
    Less t u ∧ Less u t :=
  contextual_eq_of_denote assigned_dominance h

private theorem idE_denote (atoms : Atom → Behavior) (env : Fin 0 → Behavior) :
    idE.denote atoms env = Algebra.denote .identity := by
  apply ext
  intro x
  rw [GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_var, Fin.cases_zero, Behavior.identity_apply]

/-- The generic unit at every code lies above the identity. -/
theorem unit_le {n : Nat} (t : Code n) :
    Less idE (compE (pairE t).2 (pairE t).1) := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      apply (eqv fun atoms env => ?_).1
      rw [idE_denote]
      simp only [pairE, compE, iE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
      exact (Algebra.identity_comp _).symm
    | some i =>
      apply (contextual_identity_le_unit i).trans
      apply (eqv fun atoms env => ?_).1
      apply ext
      intro x
      simp only [unitFunction, pairE, compE, GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_app,
        GenericABind.Expr.denote_atom, GenericABind.Expr.denote_code, ← Behavior.denote_eq, GenericABind.Expr.denote_var, Fin.cases_zero]
      exact (Behavior.comp_apply _ _ _).symm
  | arrow a b ha hb =>
    have h1 : Less idE (arrE idE idE) := by
      apply (eqv fun atoms env => ?_).1
      simp only [denote_arrE, idE_denote]
      apply ext
      intro f
      apply ext
      intro x
      rw [TypeConstruction.arrow_apply, Behavior.identity_apply, Behavior.identity_apply,
        Behavior.identity_apply]
    have h2 : Less (arrE idE idE)
        (arrE (compE (pairE a).2 (pairE a).1)
          (compE (pairE b).2 (pairE b).1)) :=
      ((Less.refl _).app ha).app hb
    refine h1.trans (h2.trans (eqv fun atoms env => ?_).1)
    simp only [pairE, denote_arrE, compE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code,
      ← Behavior.denote_eq]
    exact (TypeConstruction.arrow_comp _ _ _ _).symm

private theorem retract_le_cast {n : Nat} (t : Code n) {x : Behavior}
    (hx : app (codeRaw t) x = x) (atoms : Atom → Behavior)
    (hadm : ∀ a, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) :
    app (probePair (extendAssign (livePairs atoms)) t).1 x ≤ x := by
  have h := transport_le_codeRaw t (ρ := livePairs atoms) (fun i => hadm i) x
  rwa [hx] at h

/-- The generic section at the domain moves every fixed point up. -/
theorem le_section {n : Nat} (a : Code n) {X : Observation.Code} (hx : app (codeRaw a) (ofCode X) = ofCode X) :
    Less (GenericABind.Expr.code X) ((pairE a).2.app (.code X)) := by
  have h1 : Less (GenericABind.Expr.code X) (idE.app (.code X)) :=
    (eqv fun atoms env => by
      rw [GenericABind.Expr.denote_app, idE_denote, Behavior.identity_apply]).1
  have h2 := (unit_le a).app (Less.refl (GenericABind.Expr.code X))
  have h3 : Less ((compE (pairE a).2 (pairE a).1).app (.code X))
      ((pairE a).2.app ((pairE a).1.app (.code X))) :=
    (eqv fun atoms env => by
      simp only [compE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
      exact Behavior.comp_apply _ _ _).1
  have h4 : Less ((pairE a).1.app (.code X)) (GenericABind.Expr.code X) := by
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms hadm env
    rw [GenericABind.Expr.denote_app, (denote_pairE a atoms env).1, GenericABind.Expr.denote_code]
    exact retract_le_cast a hx atoms hadm
  exact h1.trans (h2.trans (h3.trans ((Less.refl _).app h4)))

/-- The generic retraction at `b` sends `f x` below `f x`. -/
theorem retract_app_le {n : Nat} (a b : Code n) {F X : Observation.Code}
    (hf : app (codeRaw (.arrow a b)) (ofCode F) = ofCode F)
    (hx : app (codeRaw a) (ofCode X) = ofCode X) :
    Less ((pairE b).1.app ((GenericABind.Expr.code F).app (.code X))) ((GenericABind.Expr.code F).app (.code X)) := by
  have h1 := (Less.refl (pairE b).1).app ((Less.refl (GenericABind.Expr.code F)).app (le_section a hx))
  refine h1.trans ?_
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms hadm env
  simp only [GenericABind.Expr.denote_app, (denote_pairE a atoms env).2,
    (denote_pairE b atoms env).1, GenericABind.Expr.denote_code]
  have h := retract_le_cast (.arrow a b) hf atoms hadm
  have h' := app_mono h (le_refl (ofCode X))
  rwa [probe_retract_at] at h'

private def assignmentPair {n : Nat} (ρ : Fin n → PairData) (a : Nat) : PairData :=
  if ha : a < n then ρ ⟨a, ha⟩ else extendAssign ρ none

private def assignmentAtoms {n : Nat} (ρ : Fin n → PairData) : Atom → Behavior
  | .retract a => (assignmentPair ρ a).1
  | .sec a => (assignmentPair ρ a).2
  | .rigid _ => Algebra.denote .identity

private theorem livePairs_assignmentAtoms {n : Nat} (ρ : Fin n → PairData) :
    livePairs (assignmentAtoms ρ) = ρ := by
  funext i
  simp only [livePairs, assignmentAtoms, assignmentPair, i.isLt, dite_true]

private theorem assignmentAtoms_admissible {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) (a : Nat) :
    Algebra.Admissible (assignmentAtoms ρ (.retract a)) (assignmentAtoms ρ (.sec a)) := by
  by_cases ha : a < n
  · simpa only [assignmentAtoms, assignmentPair, ha, dite_true] using hρ ⟨a, ha⟩
  · simpa only [assignmentAtoms, assignmentPair, ha, dite_false, extendAssign_none]
      using (Algebra.admissible_identity (D := Behavior))

end GenericCast

open GenericCast

private theorem exists_code_rep (x : Behavior) : ∃ t : Observation.Code, ofCode t = x := by
  induction x using Quotient.inductionOn with | h t => exact ⟨t, rfl⟩

/-- The application rule for every finite number of bound type variables,
with `any` at either polarity. -/
theorem codeRaw_fixed_app_all {n : Nat} {a b : Code n} {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (hx : app (codeRaw a) x = x) :
    app (codeRaw b) (app f x) = app f x := by
  apply le_antisymm ?_ (codeRaw_extensive b _)
  obtain ⟨F, rfl⟩ := exists_code_rep f
  obtain ⟨X, rfl⟩ := exists_code_rep x
  refine (codeRaw_head_le_iff b _ _ []).mpr fun ρ hρ => ?_
  have h := (retract_app_le a b hf hx).semanticLess_of_nameBound_zero
    assigned_dominance (by rfl) (assignmentAtoms ρ) (assignmentAtoms_admissible hρ) Fin.elim0
  simpa only [GenericABind.Expr.denote_app, GenericABind.Expr.denote_code,
    (denote_pairE b _ _).1, livePairs_assignmentAtoms, applyList] using h

/-- The application rule in the combinator form of the Horn rules: for code
terms `a` and `b` built from `VAR`, `ANY` and `ARR`, writing
`CAST c = A (fun r s => c <r, s> K)`, if `CAST (ARR a b) f = f` and
`CAST a x = x` then `CAST b (f x) = f x`. -/
theorem IsCodeTerm.app_fixed {a b : Behavior} (ha : IsCodeTerm a) (hb : IsCodeTerm b)
    {f x : Behavior}
    (hf : app (app aConstructor
      (app CodeCombinator.codeGen (app (app CodeCombinator.arr a) b))) f = f)
    (hx : app (app aConstructor (app CodeCombinator.codeGen a)) x = x) :
    app (app aConstructor (app CodeCombinator.codeGen b)) (app f x) = app f x := by
  obtain ⟨ta, rfl⟩ := ha.exists_code
  obtain ⟨tb, rfl⟩ := hb.exists_code
  rw [aConstructor_codeGen] at hx ⊢
  rw [show app (app CodeCombinator.arr (codeTerm ta)) (codeTerm tb) = codeTerm (.arrow ta tb)
    from rfl, aConstructor_codeGen] at hf
  exact codeRaw_fixed_app_all hf hx

end Hstar.Hereditary
