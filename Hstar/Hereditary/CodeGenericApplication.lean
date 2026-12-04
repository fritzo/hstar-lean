module

public import Hstar.GenericABind.Denote
public import Hstar.Hereditary.CodeCombinators
import Hstar.GenericABind.OpenUnit
import Hstar.GenericABind.ContextualLaws
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.FullAdequacy
import Hstar.A.Reduction

/-!
# The application rule at every one-variable code

For every one-variable code, with `any` at any polarity, applying a fixed
point at `a -> b` to a fixed point at `a` gives a fixed point at `b`
(`codeRaw_fixed_app_all`):

```text
A ga f = f    A gb x = x
------------------------
   A gc (f x) = f x
```

Concrete admissible pairs need not satisfy `I <= s o r`, and the direct
argument needs `x <= s_a x` for the section `s_a` of the domain. The
generic pair of the reduction machine supplies it. Inside the scope of its
binder the generic pair is a Galois insertion for contextual order
(`GenericABind.contextual_identity_le_unit`). The unit lifts through
arrows, since the unit at `a -> b` is the arrow of the units at `a` and `b`
(`GenericCast.unit_le`). So the generic section at the domain moves every
fixed point up (`GenericCast.le_section`), and the generic retraction at
`b` sends `f x` below `f x` (`GenericCast.retract_app_le`). The machine
opens a binder with a fresh pair, so a bound on the opened body bounds the
binder (`GenericCast.less_bind_of_open`). The cast at `b` lies below that
binder, and the bound transfers to behaviors by the agreement of
contextual and observational order on codes (`GenericABind.code_order_iff`).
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

/-- `f o g` as a term. -/
def compE {n : Nat} (f g : GenericABind.Expr n) : GenericABind.Expr n :=
  ((GenericABind.Expr.code (.ofTerm .b)).app f).app g

/-- The identity as a code. -/
def iE {n : Nat} : GenericABind.Expr n := .code (.ofTerm .identity)

/-- The retraction and section terms of a code, given terms for the
retraction and section of its atom. -/
def pairE {n : Nat} (r s : GenericABind.Expr n) : Code 1 → GenericABind.Expr n × GenericABind.Expr n
  | .atom none => (iE, iE)
  | .atom (some _) => (r, s)
  | .arrow a b =>
    (arrE (pairE r s a).2 (pairE r s b).1, arrE (pairE r s a).1 (pairE r s b).2)

private theorem codePairAt_arrow (a b : Code 1) (r s : Behavior) :
    codePairAt (.arrow a b) r s =
      (TypeConstruction.arrow (codePairAt a r s).2 (codePairAt b r s).1,
        TypeConstruction.arrow (codePairAt a r s).1 (codePairAt b r s).2) := by
  refine Prod.ext ?_ ?_ <;> apply ext <;> intro f <;> apply ext <;> intro x
  · rw [TypeConstruction.arrow_apply, probe_retract_at]
  · rw [TypeConstruction.arrow_apply, probe_section_at]

theorem denote_pairE {n : Nat} (r s : GenericABind.Expr n) (t : Code 1) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    (pairE r s t).1.denote atoms env = (codePairAt t (r.denote atoms env) (s.denote atoms env)).1 ∧
      (pairE r s t).2.denote atoms env =
        (codePairAt t (r.denote atoms env) (s.denote atoms env)).2 := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      simp only [pairE, iE, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
      exact ⟨rfl, rfl⟩
    | some i => exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [pairE, arrE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq, ha.1, ha.2,
      hb.1, hb.2, codePairAt_arrow]
    exact ⟨rfl, rfl⟩

theorem subst_pairE (σ : Fin 2 → GenericABind.Expr 0) (t : Code 1) :
    (pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) t).1.subst σ = (pairE (σ 1) (σ 0) t).1 ∧
      (pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) t).2.subst σ = (pairE (σ 1) (σ 0) t).2 := by
  induction t with
  | atom o => cases o <;> exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [pairE, arrE, GenericABind.Expr.subst, ha.1, ha.2, hb.1, hb.2, and_self]

theorem nameBound_pairE_var (t : Code 1) :
    (pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) t : GenericABind.Expr 2 × GenericABind.Expr 2).1.nameBound = 0 ∧
      (pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) t : GenericABind.Expr 2 × GenericABind.Expr 2).2.nameBound = 0 := by
  induction t with
  | atom o => cases o <;> exact ⟨rfl, rfl⟩
  | arrow a b ha hb =>
    simp only [pairE, arrE, GenericABind.Expr.nameBound, ha.1, ha.2, hb.1, hb.2]
    exact ⟨rfl, rfl⟩

/-- The identity as a lambda term. -/
abbrev idE : GenericABind.Expr 0 := .lam (.var 0)

/-- The generic retraction and section of pair name zero. -/
abbrev gR : GenericABind.Expr 0 := .atom (.retract 0)
abbrev gS : GenericABind.Expr 0 := .atom (.sec 0)

theorem nameBound_pairE_generic (t : Code 1) :
    (pairE gR gS t).1.nameBound ≤ 1 ∧ (pairE gR gS t).2.nameBound ≤ 1 := by
  induction t with
  | atom o =>
    cases o
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨le_rfl, le_rfl⟩
  | arrow a b ha hb =>
    simp only [pairE, arrE, GenericABind.Expr.nameBound]
    omega

private theorem eqv {t u : GenericABind.Expr 0} (h : ∀ atoms env, t.denote atoms env = u.denote atoms env) :
    Less t u ∧ Less u t :=
  contextual_eq_of_denote assigned_dominance h

private theorem idE_denote (atoms : Atom → Behavior) (env : Fin 0 → Behavior) :
    idE.denote atoms env = Algebra.denote .identity := by
  apply ext
  intro x
  rw [GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_var, Fin.cases_zero, Behavior.identity_apply]

/-- The generic unit at every code lies above the identity. -/
theorem unit_le (t : Code 1) :
    Less idE (compE (pairE gR gS t).2 (pairE gR gS t).1) := by
  induction t with
  | atom o =>
    cases o with
    | none =>
      apply (eqv fun atoms env => ?_).1
      rw [idE_denote]
      simp only [pairE, compE, iE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
      exact (Algebra.identity_comp _).symm
    | some i =>
      apply (contextual_identity_le_unit 0).trans
      apply (eqv fun atoms env => ?_).1
      apply ext
      intro x
      simp only [unitFunction, pairE, compE, GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_app,
        GenericABind.Expr.denote_atom, GenericABind.Expr.denote_code, ← Behavior.denote_eq, GenericABind.Expr.denote_var, Fin.cases_zero]
      exact (Behavior.comp_apply _ _ _).symm
  | arrow a b ha hb =>
    have h1 : Less idE (arrE idE idE) := by
      apply (eqv fun atoms env => ?_).1
      simp only [arrE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq, idE_denote]
      apply ext
      intro f
      apply ext
      intro x
      change _ = app (app (TypeConstruction.arrow _ _) f) x
      rw [TypeConstruction.arrow_apply, Behavior.identity_apply, Behavior.identity_apply,
        Behavior.identity_apply]
    have h2 : Less (arrE idE idE)
        (arrE (compE (pairE gR gS a).2 (pairE gR gS a).1)
          (compE (pairE gR gS b).2 (pairE gR gS b).1)) :=
      ((Less.refl _).app ha).app hb
    refine h1.trans (h2.trans (eqv fun atoms env => ?_).1)
    simp only [pairE, arrE, compE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
    exact (arrow_comp' _ _ _ _).symm
where
  arrow_comp' (a b a' b' : Behavior) :
      Algebra.comp (TypeConstruction.arrow a b) (TypeConstruction.arrow a' b') =
        TypeConstruction.arrow (Algebra.comp a' a) (Algebra.comp b b') := by
    apply ext
    intro f
    apply ext
    intro x
    rw [Behavior.comp_apply, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
      TypeConstruction.arrow_apply, Behavior.comp_apply, Behavior.comp_apply]

private theorem single_assign (ρ : Fin 1 → PairData) : ρ = fun _ => ((ρ 0).1, (ρ 0).2) :=
  funext (fun i => by rw [Subsingleton.elim i 0])

private theorem retract_le_cast (t : Code 1) {x : Behavior} (hx : app (codeRaw t) x = x)
    (atoms : Atom → Behavior)
    (hadm : ∀ a, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) :
    app (codePairAt t (atoms (.retract 0)) (atoms (.sec 0))).1 x ≤ x := by
  have h := transport_le_codeRaw t (ρ := fun _ => (atoms (.retract 0), atoms (.sec 0)))
    (fun _ => hadm 0) x
  rwa [hx] at h

/-- The generic section at the domain moves every fixed point up. -/
theorem le_section (a : Code 1) {X : Observation.Code} (hx : app (codeRaw a) (ofCode X) = ofCode X) :
    Less (GenericABind.Expr.code X) ((pairE gR gS a).2.app (.code X)) := by
  have h1 : Less (GenericABind.Expr.code X) (idE.app (.code X)) :=
    (eqv fun atoms env => by
      rw [GenericABind.Expr.denote_app, idE_denote, Behavior.identity_apply]).1
  have h2 := (unit_le a).app (Less.refl (GenericABind.Expr.code X))
  have h3 : Less ((compE (pairE gR gS a).2 (pairE gR gS a).1).app (.code X))
      ((pairE gR gS a).2.app ((pairE gR gS a).1.app (.code X))) :=
    (eqv fun atoms env => by
      simp only [compE, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, ← Behavior.denote_eq]
      exact Behavior.comp_apply _ _ _).1
  have h4 : Less ((pairE gR gS a).1.app (.code X)) (GenericABind.Expr.code X) := by
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms hadm env
    rw [GenericABind.Expr.denote_app, (denote_pairE gR gS a atoms env).1, GenericABind.Expr.denote_code]
    exact retract_le_cast a hx atoms hadm
  exact h1.trans (h2.trans (h3.trans ((Less.refl _).app h4)))

/-- The generic retraction at `b` sends `f x` below `f x`. -/
theorem retract_app_le (a b : Code 1) {F X : Observation.Code}
    (hf : app (codeRaw (.arrow a b)) (ofCode F) = ofCode F)
    (hx : app (codeRaw a) (ofCode X) = ofCode X) :
    Less ((pairE gR gS b).1.app ((GenericABind.Expr.code F).app (.code X))) ((GenericABind.Expr.code F).app (.code X)) := by
  have h1 := (Less.refl (pairE gR gS b).1).app ((Less.refl (GenericABind.Expr.code F)).app (le_section a hx))
  refine h1.trans ?_
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms hadm env
  simp only [GenericABind.Expr.denote_app, (denote_pairE gR gS a atoms env).2,
    (denote_pairE gR gS b atoms env).1, GenericABind.Expr.denote_code]
  have h := retract_le_cast (.arrow a b) hf atoms hadm
  have h' := app_mono h (le_refl (ofCode X))
  rwa [probe_retract_at] at h'

private theorem nameBound_foldl (f : GenericABind.Expr 0) (args : List (GenericABind.Expr 0))
    (hargs : ∀ a ∈ args, a.nameBound = 0) : (args.foldl GenericABind.Expr.app f).nameBound = f.nameBound := by
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun a ha => hargs a (List.mem_cons_of_mem _ ha))]
    simp only [GenericABind.Expr.nameBound, hargs x List.mem_cons_self, Nat.max_zero]

/-- The machine opens a binder with a fresh pair, so a bound on the opened
body bounds the binder. -/
theorem less_bind_of_open (B : GenericABind.Expr 2) (hB : B.nameBound = 0) (hopen : (B.openPair 0).nameBound = 1)
    (Z : GenericABind.Expr 0) (hZ : Z.nameBound = 0) (h : Less (B.openPair 0) Z) : Less B.bind Z := by
  apply (closed_context_lemma hZ).mp
  intro args hargs hobs
  unfold Observes at hobs
  rw [nameBound_foldl _ _ hargs] at hobs
  change Converges B.nameBound _ at hobs
  rw [hB] at hobs
  obtain ⟨last, hd, hex⟩ := hobs
  rw [exposes_foldl_app] at hex
  cases hex with
  | bind hex =>
    apply h.applicative args
    unfold Observes
    rw [nameBound_foldl _ _ hargs, hopen]
    exact ⟨last, hd, (exposes_foldl_app _ _ _ _).mpr hex⟩

end GenericCast

open GenericCast

private theorem exists_code_rep (x : Behavior) : ∃ t : Observation.Code, ofCode t = x := by
  induction x using Quotient.inductionOn with | h t
  exact ⟨t, rfl⟩

/-- The application rule at every one-variable code: a fixed point at
`a -> b` applied to a fixed point at `a` is a fixed point at `b`, with
`any` at any polarity. -/
theorem codeRaw_fixed_app_all {a b : Code 1} {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (hx : app (codeRaw a) x = x) :
    app (codeRaw b) (app f x) = app f x := by
  apply le_antisymm ?_ (codeRaw_extensive b _)
  obtain ⟨F, rfl⟩ := exists_code_rep f
  obtain ⟨X, rfl⟩ := exists_code_rep x
  obtain ⟨c, hc⟩ := exists_code_rep (app (codeRaw b) (app (ofCode F) (ofCode X)))
  let Z : GenericABind.Expr 0 := (GenericABind.Expr.code F).app (.code X)
  let B : GenericABind.Expr 2 := .join ((pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) b).1.app ((GenericABind.Expr.code F).app (.code X)))
    ((GenericABind.Expr.var 1).app (.code (.ofTerm .bottom)))
  have hopenB : B.openPair 0 =
      .join ((pairE gR gS b).1.app Z) (gR.app (.code (.ofTerm .bottom))) := by
    change GenericABind.Expr.join (((pairE (GenericABind.Expr.var 1) (GenericABind.Expr.var 0) b).1.subst _).app _) _ = _
    rw [(subst_pairE _ b).1]
    rfl
  have hB : B.nameBound = 0 := by
    simp only [B, GenericABind.Expr.nameBound, (nameBound_pairE_var b).1]
    rfl
  have hopen : (B.openPair 0).nameBound = 1 := by
    rw [hopenB]
    have := (nameBound_pairE_generic b).1
    simp only [Z, GenericABind.Expr.nameBound]
    omega
  -- the opened body lies below `f x`
  have hbody : Less (B.openPair 0) Z := by
    rw [hopenB]
    refine Less.trans ?_ (retract_app_le a b hf hx)
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms hadm env
    rw [GenericABind.Expr.denote_join, GenericABind.Expr.denote_app (f := gR), GenericABind.Expr.denote_atom, GenericABind.Expr.denote_code,
      ← Behavior.denote_eq, denote_bottom, admissible_strict (hadm 0)]
    exact sup_le le_rfl _root_.bot_le
  have hbind := less_bind_of_open B hB hopen Z rfl hbody
  -- the cast lies below the binder
  have hcast : Less (GenericABind.Expr.code c) B.bind := by
    apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms _ env
    rw [GenericABind.Expr.denote_code, hc, GenericABind.Expr.denote_bind]
    apply (codeRaw_head_le_iff b _ _ []).mpr
    intro ρ hρ
    rw [single_assign ρ]
    simp only [applyList]
    let G := B.lam.lam.denote atoms env
    have hG := aBind_instance_le G [] (hρ 0)
    simp only [applyList] at hG
    refine le_trans ?_ hG
    rw [GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_lam_apply, GenericABind.Expr.denote_join, GenericABind.Expr.denote_app,
      (denote_pairE _ _ b atoms _).1]
    simp only [GenericABind.Expr.denote_var, GenericABind.Expr.denote_app,
      GenericABind.Expr.denote_code]
    exact le_sup_of_le_left le_rfl
  have hz : Less Z (GenericABind.Expr.code (.app F X)) :=
    (contextual_eq_of_denote assigned_dominance fun atoms env => by
      simp only [Z, GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, app_ofCode]).1
  have h := code_order_iff.mp ((hcast.trans hbind).trans hz)
  change ofCode c ≤ ofCode (.app F X) at h
  rw [hc] at h
  exact h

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
