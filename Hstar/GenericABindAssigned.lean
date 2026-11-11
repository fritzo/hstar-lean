module

public import Hstar.GenericABindFiniteChoice
public import Hstar.GenericABindFieldModel
import Hstar.GenericABindSoundness

/-! Dynamic concrete choice semantics for the extended syntax, with one
admissible assignment to all live names and a fresh choice per binder. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code HeadExpr)
open Observation.Behavior

def Expr.choiceCore {n : Nat} (t : Expr n) :
    Hstar.Expr ((Atom ⊕ Unit) ⊕ Fin n) :=
  t.toCoreBy Sum.inl (.var (.inr ()))

def Expr.denoteWith {n : Nat} (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (t : Expr n) : Behavior :=
  Algebra.eval (Sum.elim (Sum.elim atoms (fun _ => ctor)) env) t.choiceCore

theorem Expr.denoteWith_lam_apply {n : Nat} (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (t : Expr (n + 1)) (x : Behavior) :
    Behavior.app (t.lam.denoteWith ctor atoms env) x = t.denoteWith ctor atoms (Fin.cases x env) :=
  abstractCore_apply _ _ t.choiceCore x

theorem Expr.denoteWith_bind {n : Nat} (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (t : Expr (n + 2)) :
    t.bind.denoteWith ctor atoms env = Behavior.app ctor (t.lam.lam.denoteWith ctor atoms env) := rfl

theorem Expr.denoteWith_aConstructor {n : Nat} (t : Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    t.denoteWith aConstructor atoms env = t.denote atoms env := by
  induction t with
  | var | atom | code => rfl
  | app f x hf hx =>
    change Behavior.app (f.denoteWith _ _ _) (x.denoteWith _ _ _) =
      Behavior.app (f.denote _ _) (x.denote _ _)
    rw [hf, hx]
  | join f x hf hx =>
    change Behavior.app (Behavior.app (Algebra.denote .j) (f.denoteWith _ _ _)) (x.denoteWith _ _ _) =
      Behavior.app (Behavior.app (Algebra.denote .j) (f.denote _ _)) (x.denote _ _)
    rw [hf, hx]
  | lam t ht =>
    apply Observation.Behavior.ext
    intro x
    rw [denoteWith_lam_apply, denote_lam_apply, ht]
  | bind t ht =>
    rw [denoteWith_bind, denote_bind]
    congr 1
    apply Observation.Behavior.ext
    intro r
    apply Observation.Behavior.ext
    intro s
    rw [denoteWith_lam_apply, denoteWith_lam_apply, denote_lam_apply, denote_lam_apply, ht]

def PairChoice.joinValue (ps : List PairChoice) : Behavior := Algebra.denote (PairChoice.joinTerm ps)

/-- Each time the binder is opened its two fields come from a single
choice. The join is over whole pair instances. -/
theorem Expr.denoteWith_bind_choices {n : Nat} (ps : List PairChoice) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (t : Expr (n + 2)) :
    t.bind.denoteWith (PairChoice.joinValue ps) atoms env =
      List.foldr (· ⊔ ·) ⊥ (ps.map (fun p => t.denoteWith (PairChoice.joinValue ps) atoms
        (Fin.cases (Algebra.denote p.sectionTerm) (Fin.cases (Algebra.denote p.retractionTerm) env)))) := by
  rw [denoteWith_bind]
  generalize hctor : PairChoice.joinValue ps = ctor
  -- Retain the original choice list when evaluating every inner binder.
  suffices ∀ qs : List PairChoice, Behavior.app (PairChoice.joinValue qs) (t.lam.lam.denoteWith ctor atoms env) =
      List.foldr (· ⊔ ·) ⊥ (qs.map (fun p => t.denoteWith ctor atoms
        (Fin.cases (Algebra.denote p.sectionTerm) (Fin.cases (Algebra.denote p.retractionTerm) env)))) by
    simpa only [hctor] using this ps
  intro qs
  induction qs with
  | nil => change Behavior.app (Algebra.denote .bottom) _ = ⊥; rw [denote_bottom, bot_apply]
  | cons p qs ih =>
    have he : PairChoice.joinValue (p :: qs) = Algebra.denote p.term ⊔ PairChoice.joinValue qs := by
      simp only [PairChoice.joinValue, PairChoice.denote_joinTerm, List.map_cons, List.foldr_cons,
        Function.comp_apply]
    rw [he, sup_app, PairChoice.denote_term, Behavior.pair_apply,
      denoteWith_lam_apply, denoteWith_lam_apply, ih]
    rfl

private def corePattern {α : Type} (env : α → HeadExpr Unit) : Hstar.Expr α → HeadExpr Unit
  | .var a => env a
  | .const t => .const (.ofTerm t)
  | .app f x => .app (corePattern env f) (corePattern env x)

private theorem corePattern_plug {α : Type} (env : α → HeadExpr Unit)
    (source : Hstar.Expr α) (code : Code) :
    ofCode ((corePattern env source).plug code) =
      Algebra.eval (fun a => ofCode ((env a).plug code)) source := by
  induction source with
  | var => rfl
  | const => exact (Behavior.denote_eq _).symm
  | app f x hf hx =>
    change app (ofCode ((corePattern env f).plug code)) (ofCode ((corePattern env x).plug code)) = _
    rw [hf, hx]
    rfl

/-- Finite-choice compactness extends to terms with live names and to
uses of ABIND inside any number of ordinary lambdas. -/
theorem Expr.denote_finite_choice {n : Nat} (t : Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (h : t.denote atoms env ≠ ⊥) :
    ∃ ps : List PairChoice, t.denoteWith (PairChoice.joinValue ps) atoms env ≠ ⊥ := by
  classical
  let values := Sum.elim atoms env
  have repr (a : Atom ⊕ Fin n) : ∃ c : Code, ofCode c = values a :=
    Quotient.inductionOn (values a) (fun c => ⟨c, rfl⟩)
  choose codes hcodes using repr
  let pEnv : (Atom ⊕ Unit) ⊕ Fin n → HeadExpr Unit :=
    Sum.elim (Sum.elim (fun a => .const (codes (.inl a))) (fun _ => .var ()))
      (fun i => .const (codes (.inr i)))
  let p := corePattern pEnv t.choiceCore
  have hp (c : Code) : ofCode (p.plug c) = t.denoteWith (ofCode c) atoms env := by
    unfold p
    rw [corePattern_plug, Expr.denoteWith]
    congr 1
    funext a
    rcases a with (a | _) | i
    · exact hcodes (.inl a)
    · rfl
    · exact hcodes (.inr i)
  have hrun : Observation.Converges (p.plug (.ofTerm .aConstructor)) := by
    apply (converges_iff_ne_bot _).mpr
    rwa [hp, ← Behavior.denote_eq, ← aConstructor, Expr.denoteWith_aConstructor]
  obtain ⟨ps, hs⟩ := pattern_converges_finite_choice p hrun
  refine ⟨ps, ?_⟩
  have he := (converges_iff_ne_bot _).mp hs
  rwa [hp, ← Behavior.denote_eq] at he

/-- The concrete-to-generic comparison for arbitrary live worlds and
dynamic choices. A later binder may reuse the list and choose independently. -/
def AssignedDominance : Prop :=
  ∀ (ps : List PairChoice) (next : Nat) (t : Expr 0) (atoms : Atom → Behavior),
    LiveAt next t →
    (∀ a < next, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) →
    t.denoteWith (PairChoice.joinValue ps) atoms Fin.elim0 ≠ ⊥ →
    Converges next t

theorem concrete_to_generic_of_assigned_dominance (dom : AssignedDominance)
    {next : Nat} {t : Expr 0} (ht : LiveAt next t) (atoms : Atom → Behavior)
    (hadm : ∀ a < next, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a)))
    (h : t.evalClosed atoms ≠ ⊥) : Converges next t := by
  obtain ⟨ps, hp⟩ := t.denote_finite_choice atoms Fin.elim0 h
  exact dom ps next t atoms ht hadm hp

theorem closed_adequacy_of_assigned_dominance (dom : AssignedDominance) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) := by
  refine ⟨closed_adequacy_sound m, ?_⟩
  intro h
  let t := m.insert genericA
  let atoms : Atom → Behavior := fun _ => ⊥
  have ht : LiveAt 0 t := LiveAt.of_bound m.insert_generic_closed.le
  have hnonzero : t.evalClosed atoms ≠ ⊥ := by
    change (m.insert genericA).evalClosed atoms ≠ ⊥
    rw [SKJA.denote_insert_generic]
    exact (converges_iff_ne_bot _).mp h
  have he := concrete_to_generic_of_assigned_dominance dom ht atoms
    (fun a ha => False.elim (Nat.not_lt_zero a ha)) hnonzero
  change Converges t.nameBound t
  rw [m.insert_generic_closed]
  exact he

end Hstar.GenericABind
