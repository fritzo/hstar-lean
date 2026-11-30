module

import Hstar.GenericABind.Approximation
public import Hstar.ObservationContinuity
public import Hstar.A.Applications
public import Hstar.GenericABind.DynamicHead
import Hstar.GenericABind.Complete
import Hstar.GenericABind.Soundness

/-! The concrete A term realizes the generic machine, including nested
binders and higher-order uses. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code HeadExpr Probe)
open Observation.Behavior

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

private def choiceCodes : Set Code :=
  Set.range (fun ps : List PairChoice => Code.ofTerm (PairChoice.joinTerm ps))

private theorem choiceCodes_directed : ∀ b ∈ choiceCodes, ∀ c ∈ choiceCodes,
    ∃ d ∈ choiceCodes, Observation.Less b d ∧ Observation.Less c d := by
  rintro _ ⟨ps, rfl⟩ _ ⟨qs, rfl⟩
  refine ⟨_, ⟨ps ++ qs, rfl⟩, ?_, ?_⟩
  · change ofCode (Code.ofTerm (PairChoice.joinTerm ps)) ≤
      ofCode (Code.ofTerm (PairChoice.joinTerm (ps ++ qs)))
    rw [← denote_eq, ← denote_eq, PairChoice.joinTerm_append]
    exact le_sup_left
  · change ofCode (Code.ofTerm (PairChoice.joinTerm qs)) ≤
      ofCode (Code.ofTerm (PairChoice.joinTerm (ps ++ qs)))
    rw [← denote_eq, ← denote_eq, PairChoice.joinTerm_append]
    exact le_sup_right

private theorem choiceCodes_cover (args : List Code) (h : Probe (.ofTerm .aConstructor) args) :
    ∃ b ∈ choiceCodes, Probe b args := by
  have ht : args ∈ aConstructor.traces := by
    rw [aConstructor, denote_eq]
    exact h
  obtain ⟨r, s, hadm, hpos⟩ := (aConstructor_trace_iff args).mp ht
  obtain ⟨rt, hrt⟩ := exists_term r
  obtain ⟨st, hst⟩ := exists_term s
  let p : PairChoice := ⟨rt, st, by rwa [hrt, hst]⟩
  have hp : Algebra.pair (Algebra.denote p.retractionTerm : Behavior)
      (Algebra.denote p.sectionTerm) = Algebra.pair r s := by
    change Algebra.pair (Algebra.denote rt : Behavior) (Algebra.denote st) = _
    rw [hrt, hst]
  refine ⟨_, ⟨[p], rfl⟩, ?_⟩
  change args ∈ (ofCode (.ofTerm (PairChoice.joinTerm [p]))).traces
  rw [← denote_eq, PairChoice.denote_joinTerm]
  simp only [List.map_cons, Function.comp_def, List.map_nil, List.foldr_cons, List.foldr_nil, sup_bot_eq]
  rw [PairChoice.denote_term, hp]
  exact hpos

private def SKJA.pattern : SKJA → HeadExpr Unit
  | .code c => .const c
  | .a => .var ()
  | .app f x => .app f.pattern x.pattern

private theorem SKJA.pattern_plug (m : SKJA) (a : Code) : m.pattern.plug a = m.compile a := by
  induction m with
  | code | a => rfl
  | app _ _ hf hx => simp only [pattern, SKJA.compile, HeadExpr.plug, hf, hx]

theorem pattern_converges_finite_choice (p : HeadExpr Unit)
    (h : Observation.Converges (p.plug (.ofTerm .aConstructor))) :
    ∃ ps : List PairChoice, Observation.Converges (p.plug (.ofTerm (PairChoice.joinTerm ps))) := by
  obtain ⟨pad, hp⟩ := h
  obtain ⟨fuel, hw⟩ := hp.bounded
  obtain ⟨_, ⟨ps, rfl⟩, hobs⟩ := Observation.profile_cover_transfer (family := choiceCodes)
    ⟨_, ⟨[], rfl⟩⟩ choiceCodes_directed choiceCodes_cover fuel hw p
    ((List.replicate pad Code.top).map HeadExpr.const) rfl
    (HeadExpr.const_list_matches _ _)
  exact ⟨ps, hobs.converges⟩

theorem SKJA.converges_finite_choice (m : SKJA)
    (h : Observation.Converges (m.compile (.ofTerm .aConstructor))) :
    ∃ ps : List PairChoice, Observation.Converges (m.compile (.ofTerm (PairChoice.joinTerm ps))) := by
  simp only [← SKJA.pattern_plug]
  exact pattern_converges_finite_choice m.pattern (m.pattern_plug _ ▸ h)

theorem closed_adequacy_of_finite_choice (dom : FiniteChoiceDominance) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) := by
  refine ⟨closed_adequacy_sound m, ?_⟩
  intro h
  obtain ⟨ps, hp⟩ := m.converges_finite_choice h
  exact dom m ps hp

theorem closed_adequacy_of_dynamic_retraction (step : DynamicBalancedRetractionStep) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) :=
  closed_adequacy_of_finite_choice (finite_choice_dominance_of_dynamic_retraction step) m

theorem callback_adequacy (f : Term) (xs : List Term) :
    CallbackConverges f xs ↔
      applyList (app aConstructor (Algebra.denote f)) (xs.map Algebra.denote) ≠ ⊥ :=
  single_binder_adequacy dominance approximation f xs

theorem closed_adequacy (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) :=
  closed_adequacy_of_dynamic_retraction dynamic_balanced_retraction m

end Hstar.GenericABind
