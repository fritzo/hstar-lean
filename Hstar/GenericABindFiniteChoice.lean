module

public import Hstar.GenericABindAdequacy
public import Hstar.AdaptiveDensity
import Hstar.GenericABindSoundness
public import Hstar.ObservationContinuity

/-! A successful closed SKJA program uses only a finite join of admitted
pair callbacks. One join is substituted throughout the entire program. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code HeadExpr Probe)
open Observation.Behavior

structure PairChoice where
  depth : Nat
  retract : Bohm 0
  sec : Bohm 0
  accepted : adaptivePairAdmissible depth retract sec = true

def PairChoice.term (choice : PairChoice) : Term :=
  .adaptivePair choice.depth choice.retract choice.sec

def PairChoice.retractionTerm (choice : PairChoice) : Term :=
  .app (normalPairMask choice.depth choice.retract choice.sec).pairMask.compile choice.retract.compile

def PairChoice.sectionTerm (choice : PairChoice) : Term :=
  .app (normalPairMask choice.depth choice.retract choice.sec).pairMask.compile choice.sec.compile

theorem PairChoice.admissible (choice : PairChoice) :
    Algebra.Admissible (Algebra.denote choice.retractionTerm : Behavior)
      (Algebra.denote choice.sectionTerm) := by
  change Algebra.Admissible
    (app (Algebra.denote (normalPairMask choice.depth choice.retract choice.sec).pairMask.compile)
      (Algebra.denote choice.retract.compile))
    (app (Algebra.denote (normalPairMask choice.depth choice.retract choice.sec).pairMask.compile)
      (Algebra.denote choice.sec.compile))
  rw [EtaProjection.denote_compile, Bohm.denote_compile, Bohm.denote_compile]
  exact (adaptivePairAdmissible_iff _ _ _).mp choice.accepted

theorem PairChoice.denote_term (choice : PairChoice) :
    (Algebra.denote choice.term : Behavior) =
      Algebra.pair (Algebra.denote choice.retractionTerm) (Algebra.denote choice.sectionTerm) := rfl

def PairChoice.joinTerm (choices : List PairChoice) : Term :=
  choices.foldr (fun p t => .app (.app .j p.term) t) .bottom

theorem PairChoice.denote_joinTerm (choices : List PairChoice) :
    (Algebra.denote (joinTerm choices) : Behavior) =
      (choices.map (Algebra.denote ∘ term)).foldr (· ⊔ ·) ⊥ := by
  induction choices with
  | nil => exact denote_bottom
  | cons p ps ih =>
    change app (app (Algebra.denote .j) (Algebra.denote p.term))
      (Algebra.denote (joinTerm ps)) = _
    rw [j_apply, ih]
    rfl

private theorem PairChoice.joinTerm_append (ps qs : List PairChoice) :
    (Algebra.denote (joinTerm (ps ++ qs)) : Behavior) =
      Algebra.denote (joinTerm ps) ⊔ Algebra.denote (joinTerm qs) := by
  simp only [denote_joinTerm, List.map_append]
  induction ps with
  | nil => exact (bot_sup_eq _).symm
  | cons p ps ih =>
    simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, sup_assoc]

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
  have ht : args ∈ Observation.Completion.A.carrier := by
    rw [← Observation.Completion.aConstructor_eq_A]
    change args ∈ aConstructor.traces
    rw [aConstructor, denote_eq]
    exact h
  rw [Observation.Completion.A_eq_sSup_adaptivePairs] at ht
  obtain ⟨_, ⟨depth, rb, sb, hcheck, rfl⟩, hpos⟩ := ht
  let p : PairChoice := ⟨depth, rb, sb, hcheck⟩
  refine ⟨_, ⟨[p], rfl⟩, ?_⟩
  change args ∈ (ofCode (.ofTerm (PairChoice.joinTerm [p]))).traces
  rw [← denote_eq, PairChoice.denote_joinTerm]
  simp only [List.map_cons, Function.comp_def, List.map_nil, List.foldr_cons, List.foldr_nil, sup_bot_eq]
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

/-- At each dynamic binder opening the concrete machine can choose any
member of the finite list. The same list is available to duplicated
and higher-order uses. -/
def FiniteChoiceDominance : Prop :=
  ∀ (m : SKJA) (ps : List PairChoice),
    Observation.Converges (m.compile (.ofTerm (PairChoice.joinTerm ps))) →
      Observes (m.insert genericA)

theorem closed_adequacy_of_finite_choice (dom : FiniteChoiceDominance) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) := by
  refine ⟨closed_adequacy_sound m, ?_⟩
  intro h
  obtain ⟨ps, hp⟩ := m.converges_finite_choice h
  exact dom m ps hp

end Hstar.GenericABind
