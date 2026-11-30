module

public import Hstar.Adaptive.PairNormal
import Hstar.Bohm.Approximation
import Hstar.Mask.Density
import Hstar.Pair.Approximation
import Hstar.ZeroCompositeDensity

/-!
# A is the supremum of Boolean-certified adaptive pairs

There is no semantic admissibility predicate in the indexing family:
acceptance is the total Boolean test on a computed normal composite.
Every member is an explicit finite SKJ term. Constructing one finite SKJ
term that enumerates this entire accepted family remains separate.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def Term.adaptivePair (depth : Nat) (r s : Bohm 0) : Term :=
  let p := (normalPairMask depth r s).pairMask.compile
  .app (.app .pair (.app p r.compile)) (.app p s.compile)

theorem Observation.Behavior.denote_adaptivePair (depth : Nat) (r s : Bohm 0) :
    (Algebra.denote (Term.adaptivePair depth r s) : Behavior) = Algebra.pair
      (Observation.Behavior.app (normalPairMask depth r s).pairMask.denote (r.denote Fin.elim0))
      (Observation.Behavior.app (normalPairMask depth r s).pairMask.denote (s.denote Fin.elim0)) := by
  change Algebra.pair
    (Observation.Behavior.app (Algebra.denote (normalPairMask depth r s).pairMask.compile)
      (Algebra.denote r.compile))
    (Observation.Behavior.app (Algebra.denote (normalPairMask depth r s).pairMask.compile)
      (Algebra.denote s.compile)) = _
  rw [EtaProjection.denote_compile, Bohm.denote_compile, Bohm.denote_compile]

namespace Observation.Behavior

theorem admissible_context_normal_pair {r s : Behavior} (c : Context)
    (hadm : Algebra.Admissible r s) (h : c.act (Algebra.pair r s) ≠ ⊥) :
    ∃ rb sb : Bohm 0, Algebra.Admissible (rb.denote Fin.elim0) (sb.denote Fin.elim0) ∧
      c.act (Algebra.pair (rb.denote Fin.elim0) (sb.denote Fin.elim0)) ≠ ⊥ := by
  induction r using Quotient.inductionOn with | h rCode
  induction s using Quotient.inductionOn with | h sCode
  have hc : Converges (c.fill (.pair rCode sCode)) := by
    apply (converges_iff_ne_bot _).mpr
    rw [← Context.act_ofCode, ofCode_pair]
    exact h
  obtain ⟨rb, sb, _, _, ha, hc⟩ := pair_context_bohm_approx rCode sCode c hadm hc
  refine ⟨rb, sb, ha, ?_⟩
  have hn := (converges_iff_ne_bot _).mp hc
  rw [← Context.act_ofCode, ofCode_pair, code_compile_bohm, code_compile_bohm] at hn
  exact hn

/-- One accepted finite term retains the entire context, including all
uses and duplications of both fields. -/
theorem adaptivePair_context {r s : Behavior} (c : Context)
    (hadm : Algebra.Admissible r s) (h : c.act (Algebra.pair r s) ≠ ⊥) :
    ∃ (depth : Nat) (rb sb : Bohm 0), adaptivePairAdmissible depth rb sb = true ∧
      c.act (Algebra.denote (Term.adaptivePair depth rb sb)) ≠ ⊥ := by
  obtain ⟨rb, sb, ha, hn⟩ := admissible_context_normal_pair c hadm h
  obtain ⟨N, hN⟩ := rankedMask_pair_context c hn
  refine ⟨N, rb, sb, adaptivePairAdmissible_of_admissible N rb sb ha, ?_⟩
  rw [denote_adaptivePair]
  exact hN _ (normalPairMask N rb sb).pairMask_rank.down

end Observation.Behavior

namespace Observation.Completion

/-- The indexing family is determined by finite data and a total Boolean
test; no source-pair admissibility oracle occurs in it. -/
theorem A_eq_sSup_adaptivePairs : A = sSup {c | ∃ (depth : Nat) (r s : Bohm 0),
    adaptivePairAdmissible depth r s = true ∧
      c = embed (Algebra.denote (Term.adaptivePair depth r s))} := by
  apply le_antisymm
  · intro args ha
    obtain ⟨r, s, hadm, hp⟩ := (mem_A args).mp ha
    let c : Context := args.foldl Context.appLeft .hole
    have hc (f : Behavior) : c.act f = Behavior.applyList f (args.map Behavior.ofCode) :=
      Context.fold_appLeft_act args .hole f
    have hn : c.act (Algebra.pair r s) ≠ ⊥ := by
      rw [hc]
      exact (Behavior.trace_iff_applyList_ne_bot _ args).mp hp
    obtain ⟨depth, rb, sb, hcheck, hpos⟩ := Behavior.adaptivePair_context c hadm hn
    refine ⟨embed _, ⟨depth, rb, sb, hcheck, rfl⟩, ?_⟩
    apply (Behavior.trace_iff_applyList_ne_bot _ args).mpr
    rwa [hc] at hpos
  · apply sSup_le
    rintro _ ⟨depth, r, s, hcheck, rfl⟩
    rw [Behavior.denote_adaptivePair]
    exact le_sSup ⟨_, _, (adaptivePairAdmissible_iff depth r s).mp hcheck, rfl⟩

end Observation.Completion
end Hstar
