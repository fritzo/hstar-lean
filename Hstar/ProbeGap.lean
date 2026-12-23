module

public import Hstar.ProbeTopology
public import Hstar.ProbeLimit
public import Hstar.A.Topology
import Hstar.A.Reduction
import Hstar.AdjointPairs

/-! # Admissible pairs separate the sobrification from the observation completion -/

@[expose] public section

namespace Hstar.Observation.Positive

open Behavior
open Completion (Fits answers Settles)
open Filter

/-- Read an admissible pair as a single Church-encoded value. -/
def pack (a : ObservedPair) : Behavior := Algebra.pair a.pair.val.1 a.pair.val.2

theorem continuous_pack : Continuous pack := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  let f : Behavior := Algebra.denote p
  let g := Algebra.comp (app (ofCode .compose) f) (Algebra.denote .pair)
  have he : pack ⁻¹' success p = ObservedPair.success g [] := by
    ext a
    change app f (pack a) ≠ ⊥ ↔ [] ∈ (app (app g a.pair.val.1) a.pair.val.2).traces
    unfold g
    rw [trace_iff_applyList_ne_bot, Behavior.comp_apply, primitive_b_apply]
    rfl
  rw [he]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨g, [], rfl⟩

/-- A probe can mix fields after a join but must respect admissibility on a single pair. -/
theorem mixed_pair_success :
    ∃ (p : Term) (a b : ObservedPair), lhsAccepts p (pack a ⊔ pack b) ∧
      ∀ z : ObservedPair, ¬ lhsAccepts p (pack z) := by
  let a : ObservedPair := ⟨⟨(_, _), strictness_generated.admissible⟩⟩
  let b : ObservedPair := ⟨⟨(_, _), safety_generated.admissible⟩⟩
  let c : Behavior := Algebra.denote .crossBoundPairTest
  obtain ⟨p, hp⟩ := exists_term (app (ofCode .copy) c)
  have he (x : Behavior) : lhsAccepts p x ↔ app (app c x) x ≠ ⊥ := by
    rw [lhsAccepts, hp, primitive_w_apply]
  refine ⟨p, a, b, (he _).mpr ?_, fun z h => (he _).mp h ?_⟩
  · have hm := app_mono (app_mono (le_refl c) (show pack a ≤ pack a ⊔ pack b from le_sup_left))
      (show pack b ≤ pack a ⊔ pack b from le_sup_right)
    have ha : app (app c (pack a)) (pack b) = Top.top := by
      unfold c pack
      rw [crossBoundPairTest_apply, Behavior.pair_apply, Behavior.pair_apply, Behavior.k_apply]
      change app Behavior.div (app (app (app (app (Algebra.denote .k)
        (Algebra.denote .identity)) ⊥) Top.top) ⊥) = Top.top
      rw [Behavior.k_apply, Behavior.identity_apply, Behavior.top_apply, div_top]
    rw [ha] at hm
    exact fun h => _root_.top_ne_bot ((le_antisymm _root_.le_top hm).symm.trans h)
  · unfold c pack
    rw [crossBoundPairTest_apply, Behavior.pair_apply, Behavior.pair_apply, Behavior.k_apply]
    change app z.pair.val.1 (app (app (app (app (Algebra.denote .k)
      (Algebra.denote .identity)) z.pair.val.1) z.pair.val.2) ⊥) = ⊥
    rw [Behavior.k_apply, Behavior.identity_apply]
    exact le_bot_iff.mp ((Algebra.admissible_iff _ _).mp z.pair.property ⊥)

/-- The actual width samples converge on every closed probe. -/
theorem sample_settles :
    Settles (pack ∘ ObservedPair.sample) (table (pack '' Set.univ)) := by
  intro p
  by_cases h : p ∈ table (pack '' Set.univ)
  · obtain ⟨_, ⟨a, _, rfl⟩, ha⟩ := h
    have he := ObservedPair.eventually_mem ((isOpen_success p).preimage continuous_pack) a ha
    exact he.mono fun n hn => ⟨fun _ => ⟨_, ⟨a, Set.mem_univ _, rfl⟩, ha⟩, fun _ => hn⟩
  · exact Eventually.of_forall fun n => ⟨fun hn =>
      ⟨_, ⟨ObservedPair.sample n, Set.mem_univ _, rfl⟩, hn⟩, fun ha => (h ha).elim⟩

theorem explained_not_realizable :
    Explained (table (pack '' Set.univ)) ∧ ¬ ∃ X, answers X = table (pack '' Set.univ) := by
  let W := pack '' Set.univ
  have hi : IsIrreducible W := ObservedPair.irreducible.image pack continuous_pack.continuousOn
  refine ⟨explained_table hi, fun h => ?_⟩
  obtain ⟨p, a, b, hp, hn⟩ := mixed_pair_success
  have fit (z : ObservedPair) : Fits (table W) (pack z) :=
    fun _ hz => ⟨_, ⟨z, Set.mem_univ _, rfl⟩, hz⟩
  obtain ⟨_, ⟨z, _, rfl⟩, hz⟩ := ((Completion.exists_answers_iff _).mp h).2 _ _ (fit a) (fit b) p hp
  exact hn z hz

theorem exists_irreducible_closed_not_directed :
    ∃ W : Set Behavior, IsIrreducible W ∧ IsClosed W ∧ ¬ DirectedOn (· ≤ ·) W := by
  obtain ⟨h, hn⟩ := explained_not_realizable
  exact ⟨_, h.irreducible, isClosed_witnesses _, fun hd => hn (h.realizable_iff.mpr hd)⟩

theorem not_continuous_join :
    ¬ Continuous (fun z : Behavior × Behavior => z.1 ⊔ z.2) := by
  intro h
  obtain ⟨p, a, b, hp, hn⟩ := mixed_pair_success
  have ho := (isOpen_success p).preimage h
  obtain ⟨u, v, hu, ha, hv, hb, huv⟩ := mem_nhds_prod_iff'.mp
    (ho.mem_nhds (x := (pack a, pack b)) hp)
  obtain ⟨z, _, hz, hw⟩ := ObservedPair.irreducible.2 _ _ (hu.preimage continuous_pack)
    (hv.preimage continuous_pack) ⟨a, Set.mem_univ _, ha⟩ ⟨b, Set.mem_univ _, hb⟩
  have he : lhsAccepts p (pack z ⊔ pack z) := huv (a := (pack z, pack z)) ⟨hz, hw⟩
  exact hn z (sup_idem (a := pack z) ▸ he)

/-- Exactly the explained tables can be approached while never predicting
a forbidden success, even if earlier successes are later withdrawn. -/
theorem explained_iff_settles_below (T : Set Term) :
    Explained T ↔ ∃ f, Settles f T ∧ ∀ n, Fits T (f n) := by
  constructor
  · intro h
    choose f hf hs using fun n => h (Term.depthTerms n)
    exact ⟨f, fun p => (eventually_ge_atTop p.depth).mono fun n hn =>
      hs n p (Term.mem_depthTerms.mpr hn), hf⟩
  · rintro ⟨f, h, hf⟩ s
    obtain ⟨n, hn⟩ := ((eventually_all_finset s).mpr fun p _ => h p).exists
    exact ⟨_, hf n, hn⟩

/-- Both inclusions are strict, as sets of prediction tables. -/
theorem strict_hierarchy :
    Set.range answers ⊂ {T | Explained T} ∧
      {T | Explained T} ⊂ {T | ∃ f, Settles f T} := by
  refine ⟨⟨?_, fun h => explained_not_realizable.2 (h explained_not_realizable.1)⟩, ?_⟩
  · rintro T ⟨X, rfl⟩
    exact ((Completion.exists_answers_iff _).mp ⟨X, rfl⟩).1
  · constructor
    · intro T ht
      obtain ⟨f, hf, _⟩ := (explained_iff_settles_below T).mp ht
      exact ⟨f, hf⟩
    · intro h
      obtain ⟨f, T, hs, p, hp, hn⟩ := Completion.exists_unexplained_success
      have he : Explained T := h ⟨f, hs⟩
      obtain ⟨x, hx, ha⟩ := he {p}
      exact hn x hx ((ha p (by simp)).mpr hp)

end Hstar.Observation.Positive
