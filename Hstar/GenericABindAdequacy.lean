module

public import Hstar.GenericABindContexts
public import Hstar.AApplications
import Hstar.GenericABindPure

/-! The two directions for a single binder give a single-binder
convergence theorem. Substitution throughout SKJA requires a comparison
on mixed extended arguments, or a separate compositionality theorem. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code Behavior)
open Observation.Behavior

/-- A as a callback binder, with function, retraction, section in scope. -/
def genericA : Expr 0 :=
  .lam (.bind (.app (.app (.var 2) (.var 1)) (.var 0)))

private def embedContext : Observation.Context → Context 0 0
  | .hole => .hole
  | .appLeft c x => .appLeft (embedContext c) (.code x)
  | .appRight f c => .appRight (.code f) (embedContext c)

private theorem embedContext_projects (c : Observation.Context) (t : Code) :
    Projects ((embedContext c).fill (.code t)) (c.fill t) := by
  induction c with
  | hole => exact .code _
  | appLeft _ _ ih => exact .app ih (.code _)
  | appRight _ _ ih => exact .app (.code _) ih

theorem code_order_reflects {m n : Code} (h : Less (n := 0) (.code m) (.code n)) : Observation.Less m n := by
  intro c hc
  have hm := (embedContext_projects c m).converges_iff ((embedContext c).fill (.code m)).nameBound
  have hn := (embedContext_projects c n).converges_iff ((embedContext c).fill (.code n)).nameBound
  exact hn.mp (h (embedContext c) (hm.mpr hc))

def CallbackConverges (f : Term) (xs : List Term) : Prop :=
  ∃ last h, Exposes 1
    (.app (.app (.code (.ofTerm f)) (.atom (.retract 0))) (.atom (.sec 0)))
    (xs.map (fun x => .code (.ofTerm x))) last h

def Dominance : Prop := ∀ (f : Term) (xs : List Term) (r s : Behavior),
  Algebra.Admissible r s →
  applyList (app (app (Algebra.denote f) r) s) (xs.map Algebra.denote) ≠ ⊥ →
  CallbackConverges f xs

def Approximation : Prop := ∀ (f : Term) (xs : List Term),
  CallbackConverges f xs →
  ∃ r s : Behavior, Algebra.Admissible r s ∧
    applyList (app (app (Algebra.denote f) r) s) (xs.map Algebra.denote) ≠ ⊥

theorem single_binder_adequacy (dom : Dominance) (approx : Approximation)
    (f : Term) (xs : List Term) :
    CallbackConverges f xs ↔
      applyList (app aConstructor (Algebra.denote f)) (xs.map Algebra.denote) ≠ ⊥ := by
  constructor
  · intro h hz
    obtain ⟨r, s, hadm, hpos⟩ := approx f xs h
    exact hpos (((aConstructor_head_le_iff _ _ _).mp hz.le r s hadm).antisymm _root_.bot_le)
  · intro h
    by_contra hn
    apply h
    apply le_antisymm ?_ _root_.bot_le
    apply (aConstructor_head_le_iff _ _ _).mpr
    intro r s hadm
    by_contra hneg
    exact hn (dom f xs r s hadm (fun hz => hneg hz.le))

/-- The free occurrence of A in an SKJA program is an atom. Code leaves
also admit the repository's finite instrumentation and SKJ abbreviations. -/
inductive SKJA where
  | code (c : Code)
  | a
  | app (f x : SKJA) : SKJA

def SKJA.insert (a : Expr 0) : SKJA → Expr 0
  | .code c => .code c
  | .a => a
  | .app f x => .app (f.insert a) (x.insert a)

def SKJA.compile (a : Code) : SKJA → Code
  | .code c => c
  | .a => a
  | .app f x => .app (f.compile a) (x.compile a)

private theorem SKJA.projects (a : Code) (m : SKJA) : Projects (m.insert (.code a)) (m.compile a) := by
  induction m with
  | code | a => exact .code _
  | app _ _ hf hx => exact .app hf hx

theorem SKJA.insert_mono {x y : Expr 0} (h : Less x y) (m : SKJA) :
    Less (m.insert x) (m.insert y) := by
  induction m with
  | code => exact .refl _
  | a => exact h
  | app _ _ hf hx => exact hf.app hx

/-- A version of the G5 implication with the mixed-context premises made
explicit. Only closed programs with bound nominal names are compared. -/
theorem closed_adequacy_of_extended_comparisons
    (contextLemma : ∀ x y : Expr 0, x.nameBound = 0 → y.nameBound = 0 →
      ClosedApplicativeLess x y → Less x y)
    (extendedDominance : ClosedApplicativeLess (.code (.ofTerm .aConstructor)) genericA)
    (extendedApproximation : ClosedApplicativeLess genericA (.code (.ofTerm .aConstructor)))
    (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) := by
  rw [← (m.projects (.ofTerm .aConstructor)).converges_iff
    (m.insert (.code (.ofTerm .aConstructor))).nameBound]
  exact ⟨(m.insert_mono (contextLemma _ _ rfl rfl extendedApproximation)).observes,
    (m.insert_mono (contextLemma _ _ rfl rfl extendedDominance)).observes⟩

end Hstar.GenericABind
