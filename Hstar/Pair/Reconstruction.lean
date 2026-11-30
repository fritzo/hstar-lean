module

public import Hstar.ObservationCompletion
public import Hstar.Bohm
public import Hstar.ContinuationPairs
public import Hstar.Semi.Join
import Hstar.AdjointPairs
import Hstar.Pair.Approximation
import Hstar.Semi

/-!
# Observation reconstruction for A

Head probes of the aggregate have one generated-pair witness, retaining
both components together. This is the exact operational completeness
obligation, reduced to finite normal source pairs. Arbitrary contexts may
duplicate the aggregate and need different witnesses for different copies;
the context lemma transports the head-probe bound to those contexts.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation

namespace Behavior

theorem generatedPairs_trace_iff (args : List Code) :
    args ∈ generatedPairs.traces ↔
      ∃ p : PairData, GeneratedPair p ∧ args ∈ (Algebra.pair p.1 p.2).traces := by
  let family : Set Completion := {c | ∃ p : PairData,
    GeneratedPair p ∧ c = Completion.embed (Algebra.pair p.1 p.2)}
  have he : Completion.embed generatedPairs = sSup family := by
    apply le_antisymm
    · apply (Completion.embed_generatedPairs_le_iff _).mpr
      intro p hp
      exact le_sSup ⟨p, hp, rfl⟩
    · apply sSup_le
      rintro c ⟨p, hp, rfl⟩
      exact (Completion.embed_le_iff _ _).mpr hp.le_generatedPairs
  change args ∈ (Completion.embed generatedPairs).carrier ↔ _
  rw [he]
  constructor
  · rintro ⟨c, ⟨p, hp, rfl⟩, ha⟩
    exact ⟨p, hp, ha⟩
  · rintro ⟨p, hp, ha⟩
    exact ⟨Completion.embed (Algebra.pair p.1 p.2), ⟨p, hp, rfl⟩, ha⟩

/-- A successful head probe keeps the generated retraction and section correlated. -/
def PairProbeCover (r s : Behavior) : Prop :=
  ∀ args : List Code, args ∈ (Algebra.pair r s).traces →
    ∃ p : PairData, GeneratedPair p ∧ args ∈ (Algebra.pair p.1 p.2).traces

theorem pairProbeCover_iff (r s : Behavior) :
    PairProbeCover r s ↔ Algebra.pair r s ≤ generatedPairs := by
  rw [← traces_le_iff]
  exact forall_congr' (fun args => imp_congr_right
    (fun _ => (generatedPairs_trace_iff args).symm))

private theorem generatedPairs_closed :
    app generatedPairs (Algebra.denote .postPair) ≤ generatedPairs ∧
    app generatedPairs (Algebra.denote .prePair) ≤ generatedPairs ∧
    app (app (Algebra.denote .combinePairs) generatedPairs) generatedPairs ≤ generatedPairs := by
  have hh : pairStep generatedPairs ≤ generatedPairs := by
    rw [← pairStep_apply]
    exact (fixed_unfold (Algebra.denote .pairStep)).symm.le
  simp only [pairStep, sup_le_iff] at hh
  exact ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩

theorem PairProbeCover.post {p : PairData} (h : PairProbeCover p.1 p.2) :
    PairProbeCover (postPair p).1 (postPair p).2 := by
  apply (pairProbeCover_iff _ _).mpr
  have hm := app_mono ((pairProbeCover_iff _ _).mp h)
    (le_refl (Algebra.denote .postPair : Behavior))
  rw [pair_apply, postPair_apply] at hm
  exact hm.trans generatedPairs_closed.1

theorem PairProbeCover.pre {p : PairData} (h : PairProbeCover p.1 p.2) :
    PairProbeCover (prePair p).1 (prePair p).2 := by
  apply (pairProbeCover_iff _ _).mpr
  have hm := app_mono ((pairProbeCover_iff _ _).mp h)
    (le_refl (Algebra.denote .prePair : Behavior))
  rw [pair_apply, prePair_apply] at hm
  exact hm.trans generatedPairs_closed.2.1

theorem PairProbeCover.comp {p q : PairData}
    (hp : PairProbeCover p.1 p.2) (hq : PairProbeCover q.1 q.2) :
    PairProbeCover (composePair p q).1 (composePair p q).2 := by
  apply (pairProbeCover_iff _ _).mpr
  have hm := app_mono (app_mono
    (le_refl (Algebra.denote .combinePairs : Behavior))
    ((pairProbeCover_iff _ _).mp hp)) ((pairProbeCover_iff _ _).mp hq)
  rw [combinePairs_apply, pair_apply, composeFrom_apply, pair_apply, composePair_apply] at hm
  exact hm.trans generatedPairs_closed.2.2

theorem GeneratedPair.probeCover {p : PairData} (hp : GeneratedPair p) :
    PairProbeCover p.1 p.2 := (pairProbeCover_iff _ _).mpr hp.le_generatedPairs

theorem wideSemiContinuation_preservesJoin : PreservesJoin wideSemiContinuation := by
  intro x y
  apply ext
  intro f
  rw [wideSemiContinuation_apply, sup_app, wideSemiContinuation_apply,
    wideSemiContinuation_apply]
  rcases semiCandidate_range f with hf | hf | hf
  · simp only [hf, bot_apply, sup_bot_eq]
  · simp only [hf, identity_apply, sup_idem]
  · simp only [hf, top_apply, sup_top_eq]

theorem evalAt_identity_preservesJoin : PreservesJoin (evalAt (Algebra.denote .identity)) := by
  intro x y
  rw [evalAt_apply, sup_app, evalAt_apply, evalAt_apply]

/-- The maximal evaluation pair is an adjunction, in addition to being exact. -/
theorem evalAt_identity_galois :
    GaloisConnection (app (evalAt (Algebra.denote .identity)))
      (app wideSemiContinuation) := by
  apply galois_of_admissible_unit wideSemiContinuation_exact.le
  intro f
  apply Algebra.le_of_app_le
  intro g
  change app f g ≤ app (app wideSemiContinuation
    (app (evalAt (Algebra.denote .identity)) f)) g
  rw [wideSemiContinuation_apply, evalAt_apply]
  by_cases hg : g ≤ Algebra.denote .identity
  · exact (app_mono le_rfl hg).trans le_sup_left
  · rw [semiCandidate_raise hg, top_apply, sup_top_eq]
    exact _root_.le_top

/-- The entire evaluation-at-I case is equivalent to covering its maximal pair. -/
theorem evalAt_identity_cover_iff :
    (∀ s, Algebra.Admissible (evalAt (Algebra.denote .identity)) s →
      PairProbeCover (evalAt (Algebra.denote .identity)) s) ↔
    PairProbeCover (evalAt (Algebra.denote .identity)) wideSemiContinuation := by
  simp only [pairProbeCover_iff]
  constructor
  · intro h
    exact h _ wideSemiContinuation_exact.le
  · intro h s hs
    exact (pair_mono le_rfl ((evalAt_identity_greatest_section s).mp hs)).trans h

/-- Once the maximal evaluation seed is covered, generated adjoint sections
give whole evaluation classes, including all their admissible partners. -/
theorem evalAt_section_probeCover_of_identity_cover
    (base : PairProbeCover (evalAt (Algebra.denote .identity)) wideSemiContinuation)
    {p : PairData} (hp : GeneratedPair p)
    (hgal : GaloisConnection (app p.1) (app p.2))
    (s : Behavior) (hs : Algebra.Admissible (evalAt p.2) s) :
    PairProbeCover (evalAt p.2) s := by
  let q : PairData := composePair (evalAt (Algebra.denote .identity), wideSemiContinuation)
    (prePair (postPair p))
  have hret : q.1 = evalAt p.2 := by
    have he := congrArg Prod.fst (continuation_lift p)
    exact he
  have hq : GaloisConnection (app q.1) (app q.2) :=
    galois_comp evalAt_identity_galois (galois_pre (galois_post hgal))
  have hcover : PairProbeCover q.1 q.2 := base.comp hp.probeCover.post.pre
  apply (pairProbeCover_iff _ _).mpr
  have hs' : Algebra.Admissible q.1 s := by rw [hret]; exact hs
  have hb := (pair_mono le_rfl ((admissible_galois_right_iff hq s).mp hs')).trans
    ((pairProbeCover_iff _ _).mp hcover)
  rwa [hret] at hb

end Behavior

/-- The central successful-observation reconstruction obligation. -/
def PairProbeReconstruction : Prop := ∀ rb sb : Bohm 0,
  Algebra.Admissible (rb.denote Fin.elim0) (sb.denote Fin.elim0) →
    Behavior.PairProbeCover (rb.denote Fin.elim0) (sb.denote Fin.elim0)

theorem pairProbeReconstruction_iff : PairProbeReconstruction ↔
    ∀ r s : Behavior, Algebra.Admissible r s → Algebra.pair r s ≤ Behavior.generatedPairs := by
  rw [admissible_pair_bound_iff_bohm]
  simp only [PairProbeReconstruction, Behavior.pairProbeCover_iff]

theorem Completion.ADefinable_of_probe_reconstruction (h : PairProbeReconstruction) :
    Completion.ADefinable :=
  Completion.ADefinable_of_generated_complete (pairProbeReconstruction_iff.mp h)

end Hstar.Observation
