module

import Hstar.Oracle.Transfer
import Hstar.Oracle.QLessPredicates
public import Hstar.Oracle.EffectiveTree
public import Hstar.Oracle.Joint
import Hstar.Oracle.Strength

/-! # Semidecision by a single comparison query -/

@[expose] public noncomputable section

namespace Hstar

open ClosedLambda Observation Observation.Behavior EffectiveHierarchy PartrecCompiler
open Plotkin (idB id_app)

namespace QLess

open Trees

/-- The query is computed before calling the oracle, uniformly in the input. -/
theorem exists_query_of_coanalytic {P : Nat → Prop} (hp : Coanalytic P) :
    ∃ (g : Behavior) (q : Nat → Term × Term), (∀ n, q n ∈ qlessTable ↔ P n) ∧
      ∀ n o, app (app g (num n)) o =
        app (app o (PlotkinFlat.quote (q n).1)) (PlotkinFlat.quote (q n).2) := by
  obtain ⟨e, r, he, hr, h⟩ := hp.has_computable_accessibility
  obtain ⟨edge, hedge⟩ := exists_computesChild he.to_comp
  obtain ⟨root, hroot⟩ := realizes_nat hr.to_comp
  exact ⟨selectQuery edge root, fun n => query edge (r n),
    fun n => (query_mem_qlessTable_iff hedge _).trans (h n).symm,
    fun n o => selectQuery_apply hroot edge o n⟩

theorem semidecide {P : Nat → Prop} (hp : Coanalytic P) :
    ∃ t : Term, ∀ n, sem qlessTable (.app t (numTerm n)) = verdict (P n) := by
  obtain ⟨g, q, hq, hg⟩ := exists_query_of_coanalytic hp
  refine ⟨termOf g, fun n => ?_⟩
  rw [← hq n]
  apply sem_of_query
  intro o
  change app (app (Algebra.denote (termOf g)) (Algebra.denote (numTerm n))) o = _
  rw [denote_termOf, denote_numTerm, hg]

end QLess

namespace JointOracle

/-- Success returns the identity and failure returns bottom. -/
def ComputesSemiPredicate (t : Term) (P : Nat → Prop) : Prop := ∀ n,
  meaning (QLess.prog (Algebra.denote (.app t (numTerm n)))) = QLess.verdict (P n)

theorem computesSemiPredicate_iff_coanalytic (P : Nat → Prop) :
    (∃ t : Term, ComputesSemiPredicate t P) ↔ Coanalytic P := by
  classical
  constructor
  · rintro ⟨t, h⟩
    have ht : Primrec fun n => encodeTerm (.app t (numTerm n)) :=
      QLess.primrec_appIndex.comp (Primrec.const _) primrec_encodeNum
    refine (QLess.jointObservation_coanalytic ht [termOf (Top.top : Behavior)]).congr fun n => ?_
    rw [h n, QLess.verdict]
    by_cases hp : P n <;>
      simp [hp, Completion.mem_embed, ← mem_traces_app, ← denote_eq, denote_termOf,
        id_app, traces_bot, nil_mem_traces_top]
  · intro hp
    obtain ⟨t, ht⟩ := QLess.semidecide hp
    exact ⟨termOf (liftComparison t), fun n => (meaning_liftComparison t n).trans (ht n)⟩

end JointOracle

end Hstar
