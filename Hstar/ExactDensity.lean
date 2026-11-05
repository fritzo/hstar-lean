module

public import Hstar.CallbackObservations
import Hstar.AdjointPairs
import Hstar.BohmStrictness
import Hstar.BohmTopSubstitution
import Hstar.ExactStrictness
import Hstar.PermutationReconstruction
import Hstar.TypeClashes

/-!
# Exact pairs are dense in the original generated candidate

Every successful observation of an original generated pair has an exact
generated witness. BOT/TOP is handled by finite callback induction and
DIV/BOT by uniform arity approximation. Density is preserved by the pair
operations, retaining one witness throughout each observation.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation.Behavior

theorem safety_exact_callback (b : Bohm 2) (hobs : b.denote (pairEnv ⊥ ⊤) ≠ ⊥) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      b.denote (pairEnv p.1 p.2) ≠ ⊥ := by
  suffices hall : ∀ fuel (b : Bohm 2), b.weight ≤ fuel → b.denote (pairEnv ⊥ ⊤) ≠ ⊥ →
      ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
        b.denote (pairEnv p.1 p.2) ≠ ⊥ from hall b.weight b le_rfl hobs
  intro fuel
  induction fuel with
  | zero => intro b hb; have hp := b.weight_pos; omega
  | succ fuel ih =>
    intro b hb hpos
    cases b with
    | bot => exact False.elim (hpos (Bohm.denote_bot _))
    | top =>
      simp only [Bohm.denote_top] at hpos ⊢
      exact ExactMayCovered.constant (⊤ : Behavior) ⊥ ⊤ safety_generated.admissible hpos
    | join a b =>
      by_cases ha : a.denote (pairEnv ⊥ ⊤) = ⊥
      · have hbp : b.denote (pairEnv ⊥ ⊤) ≠ ⊥ := by
          simpa only [Bohm.denote_join, ha, bot_sup_eq] using hpos
        obtain ⟨p, hp, he, hh⟩ := ih b
          (by change a.weight + b.weight + 1 ≤ fuel + 1 at hb; omega) hbp
        refine ⟨p, hp, he, ?_⟩
        rw [Bohm.denote_join]
        intro hz
        exact hh ((le_sup_right.trans_eq hz).antisymm _root_.bot_le)
      · obtain ⟨p, hp, he, hh⟩ := ih a
          (by change a.weight + b.weight + 1 ≤ fuel + 1 at hb; omega) ha
        refine ⟨p, hp, he, ?_⟩
        rw [Bohm.denote_join]
        intro hz
        exact hh ((le_sup_left.trans_eq hz).antisymm _root_.bot_le)
    | lam b =>
      have hbp := app_top_ne_bot hpos
      rw [Bohm.denote_lam_apply, ← Bohm.denote_substTop] at hbp
      obtain ⟨p, hp, he, hh⟩ := ih b.substTop (by
        have hw := b.substTop_weight
        change b.weight + 1 ≤ fuel + 1 at hb
        omega) hbp
      refine ⟨p, hp, he, ?_⟩
      intro hz
      apply hh
      rw [Bohm.denote_substTop, ← Bohm.denote_lam_apply, hz, bot_apply]
    | kon b =>
      have hbp := app_top_ne_bot hpos
      rw [Bohm.denote_kon_apply] at hbp
      obtain ⟨p, hp, he, hh⟩ := ih b
        (by change b.weight + 1 ≤ fuel + 1 at hb; omega) hbp
      refine ⟨p, hp, he, ?_⟩
      intro hz
      apply hh
      rw [← Bohm.denote_kon_apply _ _ ⊤, hz, bot_apply]
    | head v bs =>
      cases v using Fin.cases with
      | zero => exact exactMayCovered_section_head bs ⊥ ⊤ safety_generated.admissible hpos
      | succ v =>
        have hv : v = 0 := Subsingleton.elim _ _
        subst v
        rw [Bohm.denote_head_values] at hpos
        change applyList ⊥ (bs.values (pairEnv ⊥ ⊤)) ≠ ⊥ at hpos
        rw [applyList_bot] at hpos
        exact False.elim (hpos rfl)

/-- Extending one fixed source pair's finite callback witnesses to any closed callback. -/
theorem fixed_exact_callback_extension (r s f : Behavior)
    (h : ∀ b : Bohm 2, b.denote (pairEnv r s) ≠ ⊥ →
      ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
        b.denote (pairEnv p.1 p.2) ≠ ⊥)
    (hobs : app (app f r) s ≠ ⊥) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      app (app f p.1) p.2 ≠ ⊥ := by
  induction r using Quotient.inductionOn with | h r
  induction s using Quotient.inductionOn with | h sec
  let c : Context := .appLeft (.appLeft .hole r) sec
  obtain ⟨b, hb, hpos⟩ := c.bohm_ne_bot (f := f) hobs
  have hp : (b.etaBody 2).denote (pairEnv (ofCode r) (ofCode sec)) ≠ ⊥ := by
    rw [Bohm.denote_etaBody]
    exact hpos
  obtain ⟨p, hgen, he, hp⟩ := h (b.etaBody 2) hp
  rw [Bohm.denote_etaBody] at hp
  change app (app (b.denote Fin.elim0) p.1) p.2 ≠ ⊥ at hp
  refine ⟨p, hgen, he, ?_⟩
  intro hz
  apply hp
  exact ((app_mono (app_mono hb le_rfl) le_rfl).trans_eq hz).antisymm _root_.bot_le

def ExactPairDense (p : PairData) : Prop := ∀ g : Behavior,
  app g (Algebra.pair p.1 p.2) ≠ ⊥ →
    ∃ q : PairData, GeneratedPair q ∧ Algebra.comp q.1 q.2 = Algebra.denote .identity ∧
      app g (Algebra.pair q.1 q.2) ≠ ⊥

theorem ExactPairDense.of_finite {p : PairData}
    (h : ∀ b : Bohm 2, b.denote (pairEnv p.1 p.2) ≠ ⊥ →
      ∃ q : PairData, GeneratedPair q ∧ Algebra.comp q.1 q.2 = Algebra.denote .identity ∧
        b.denote (pairEnv q.1 q.2) ≠ ⊥) : ExactPairDense p := by
  intro g hobs
  induction g using Quotient.inductionOn with | h code
  let c : Context := .appRight code .hole
  obtain ⟨f, hf⟩ := c.pair_callback
  have hh : app (app f p.1) p.2 ≠ ⊥ := by rwa [hf]
  obtain ⟨q, hq, he, hh⟩ := fixed_exact_callback_extension p.1 p.2 f h hh
  refine ⟨q, hq, he, ?_⟩
  rwa [hf] at hh

theorem ExactPairDense.of_exact {p : PairData} (hp : GeneratedPair p)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) : ExactPairDense p :=
  fun _ h => ⟨p, hp, he, h⟩

theorem prePair_exact (p : PairData)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    Algebra.comp (prePair p).1 (prePair p).2 = Algebra.denote .identity := by
  apply ext
  intro f
  apply ext
  intro x
  rw [comp_apply, identity_apply]
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .cb) p.2)
    (Algebra.app (Algebra.app (Algebra.denote .cb) p.1) f)) x = app f x
  rw [Algebra.cb_apply, Algebra.cb_apply]
  have hh := congrArg (fun q : Behavior => app q x) he
  rw [comp_apply, identity_apply] at hh
  change app f (app p.1 (app p.2 x)) = app f x
  rw [hh]

theorem ExactPairDense.post {p : PairData} (h : ExactPairDense p) : ExactPairDense (postPair p) := by
  intro g hobs
  let f := Algebra.comp g (evalAt (Algebra.denote .postPair))
  have hh : app f (Algebra.pair p.1 p.2) ≠ ⊥ := by
    change app (Algebra.comp g (evalAt (Algebra.denote .postPair))) (Algebra.pair p.1 p.2) ≠ ⊥
    rw [comp_apply, evalAt_apply, pair_apply, postPair_apply]
    exact hobs
  obtain ⟨q, hq, he, hh⟩ := h f hh
  refine ⟨postPair q, hq.post, postIter_exact 1 he, ?_⟩
  change app (Algebra.comp g (evalAt (Algebra.denote .postPair))) (Algebra.pair q.1 q.2) ≠ ⊥ at hh
  rwa [comp_apply, evalAt_apply, pair_apply, postPair_apply] at hh

theorem ExactPairDense.pre {p : PairData} (h : ExactPairDense p) : ExactPairDense (prePair p) := by
  intro g hobs
  let f := Algebra.comp g (evalAt (Algebra.denote .prePair))
  have hh : app f (Algebra.pair p.1 p.2) ≠ ⊥ := by
    change app (Algebra.comp g (evalAt (Algebra.denote .prePair))) (Algebra.pair p.1 p.2) ≠ ⊥
    rw [comp_apply, evalAt_apply, pair_apply, prePair_apply]
    exact hobs
  obtain ⟨q, hq, he, hh⟩ := h f hh
  refine ⟨prePair q, hq.pre, prePair_exact q he, ?_⟩
  change app (Algebra.comp g (evalAt (Algebra.denote .prePair))) (Algebra.pair q.1 q.2) ≠ ⊥ at hh
  rwa [comp_apply, evalAt_apply, pair_apply, prePair_apply] at hh

theorem combine_pair_pair (p q : PairData) :
    app (app (Algebra.denote .combinePairs) (Algebra.pair p.1 p.2)) (Algebra.pair q.1 q.2) =
      Algebra.pair (composePair p q).1 (composePair p q).2 := by
  rw [combinePairs_apply, pair_apply, composeFrom_apply, pair_apply, composePair_apply]

theorem ExactPairDense.comp {p q : PairData} (hp : ExactPairDense p) (hq : ExactPairDense q) :
    ExactPairDense (composePair p q) := by
  intro g hobs
  let f := Algebra.comp g (Algebra.comp (evalAt (Algebra.pair q.1 q.2)) (Algebra.denote .combinePairs))
  have hh : app f (Algebra.pair p.1 p.2) ≠ ⊥ := by
    change app (Algebra.comp g (Algebra.comp (evalAt (Algebra.pair q.1 q.2))
      (Algebra.denote .combinePairs))) (Algebra.pair p.1 p.2) ≠ ⊥
    rw [comp_apply, comp_apply, evalAt_apply, combine_pair_pair]
    exact hobs
  obtain ⟨p', hp', hep', hh⟩ := hp f hh
  change app (Algebra.comp g (Algebra.comp (evalAt (Algebra.pair q.1 q.2))
    (Algebra.denote .combinePairs))) (Algebra.pair p'.1 p'.2) ≠ ⊥ at hh
  rw [comp_apply, comp_apply, evalAt_apply] at hh
  let f' := Algebra.comp g (app (Algebra.denote .combinePairs) (Algebra.pair p'.1 p'.2))
  have hh' : app f' (Algebra.pair q.1 q.2) ≠ ⊥ := by
    change app (Algebra.comp g (app (Algebra.denote .combinePairs) (Algebra.pair p'.1 p'.2)))
      (Algebra.pair q.1 q.2) ≠ ⊥
    rwa [comp_apply]
  obtain ⟨q', hq', heq', hh'⟩ := hq f' hh'
  refine ⟨composePair p' q', hp'.comp hq', exact_composePair p' q' hep' heq', ?_⟩
  change app (Algebra.comp g (app (Algebra.denote .combinePairs) (Algebra.pair p'.1 p'.2)))
    (Algebra.pair q'.1 q'.2) ≠ ⊥ at hh'
  rwa [comp_apply, combine_pair_pair] at hh'

theorem GeneratedPair.exactDense {p : PairData} (hp : GeneratedPair p) : ExactPairDense p := by
  induction hp with
  | seed h =>
    simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, denote_bottom, denote_top, denote_div] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ExactPairDense.of_exact identity_pair_generated (Algebra.identity_comp _)
    · exact ExactPairDense.of_finite safety_exact_callback
    · exact ExactPairDense.of_finite div_bot_exact_callback
    · exact ExactPairDense.of_exact (by
        apply GeneratedPair.seed
        simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))) Algebra.comp_copy_join
    · exact ExactPairDense.of_exact exchange_pair_generated Algebra.comp_exchange_exchange
    · exact ExactPairDense.of_exact lower_raise_generated lower_raise_pair
    · exact ExactPairDense.of_exact push_pull_generated push_pull_pair
  | post _ ih => exact ih.post
  | pre _ ih => exact ih.pre
  | comp _ _ ih ih' => exact ih.comp ih'

/-- Exactification preserves the whole finite callback, not just one component use. -/
theorem GeneratedPair.exact_callback {p : PairData} (hp : GeneratedPair p) (b : Bohm 2)
    (h : b.denote (pairEnv p.1 p.2) ≠ ⊥) :
    ∃ q : PairData, GeneratedPair q ∧ Algebra.comp q.1 q.2 = Algebra.denote .identity ∧
      b.denote (pairEnv q.1 q.2) ≠ ⊥ := by
  have hh : app (evalAt (normalCallback b)) (Algebra.pair p.1 p.2) ≠ ⊥ := by
    rwa [evalAt_apply, pair_apply, normalCallback_apply]
  obtain ⟨q, hq, he, hh⟩ := hp.exactDense (evalAt (normalCallback b)) hh
  refine ⟨q, hq, he, ?_⟩
  rwa [evalAt_apply, pair_apply, normalCallback_apply] at hh

theorem exact_callbacks_iff_normal_may :
    (∀ b : Bohm 2, ExactMayCovered (fun r s => b.denote (pairEnv r s))) ↔
      NormalCallbackMayReconstruction := by
  refine ⟨normal_callback_may_of_exact, ?_⟩
  intro h b r s hadm hobs
  obtain ⟨p, hp, hh⟩ := h b r s hadm hobs
  exact hp.exact_callback b hh

end Hstar.Observation.Behavior
