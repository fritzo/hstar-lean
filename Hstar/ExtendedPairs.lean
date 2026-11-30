module

public import Hstar.Pair.Closure
public import Hstar.ContinuationPairs
public import Hstar.Semi.Join
import Hstar.AdjointPairs
import Hstar.ArityAdjoints
import Hstar.Pair.Reconstruction
import Hstar.Semi

/-!
# A finite candidate with the missing binder and evaluation constructors

Add K/push for unused binders and the maximal evaluation-at-I pair supplied
by SEMI. Both are adjunctions and preserve binary joins in both components.
The resulting term is sound in the completed observation order. No claim
that these additions are necessary, or that the enlarged family is complete,
is made.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar

namespace Term

def extendedPairSeeds : List (Term × Term) := pairSeeds ++
  [(.k, .push), (.evalAt .identity, .wideSemiContinuation)]

def extendedPairs : Term := pairClosure extendedPairSeeds

end Term

namespace Observation.Behavior

def extendedPairSeeds : List PairData := seedValues Term.extendedPairSeeds
abbrev ExtendedPair := GeneratedFrom extendedPairSeeds
def extendedPairs : Behavior := pairClosure Term.extendedPairSeeds

theorem extendedPairSeeds_eq : extendedPairSeeds = pairSeeds ++
    [(raise, push), (evalAt (Algebra.denote .identity), wideSemiContinuation)] := by
  rw [extendedPairSeeds, Term.extendedPairSeeds, seedValues, List.map_append]
  rfl

theorem GeneratedPair.extended {p : PairData} (hp : GeneratedPair p) : ExtendedPair p := by
  induction hp with
  | seed hp =>
    apply GeneratedFrom.seed
    rw [extendedPairSeeds_eq]
    exact List.mem_append_left _ hp
  | post _ ih => exact .post ih
  | pre _ ih => exact .pre ih
  | comp _ _ ih ih' => exact .comp ih ih'

theorem raise_push_extended : ExtendedPair (raise, push) := by
  apply GeneratedFrom.seed
  rw [extendedPairSeeds_eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem evalAt_identity_extended :
    ExtendedPair (evalAt (Algebra.denote .identity), wideSemiContinuation) := by
  apply GeneratedFrom.seed
  rw [extendedPairSeeds_eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem extendedPairSeeds_admissible {p : PairData} (hp : p ∈ extendedPairSeeds) :
    Algebra.Admissible p.1 p.2 := by
  rw [extendedPairSeeds_eq] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact pairSeeds_admissible hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact raise_push_admissible
    · exact wideSemiContinuation_exact.le

theorem ExtendedPair.admissible {p : PairData} (hp : ExtendedPair p) :
    Algebra.Admissible p.1 p.2 :=
  GeneratedFrom.admissible (fun _ h => extendedPairSeeds_admissible h) hp

theorem extendedPairSeeds_preservesJoin {p : PairData} (hp : p ∈ extendedPairSeeds) :
    PreservesJoin p.1 ∧ PreservesJoin p.2 := by
  rw [extendedPairSeeds_eq] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact pairSeeds_preservesJoin hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨k_preservesJoin, push_preservesJoin⟩
    · exact ⟨evalAt_identity_preservesJoin, wideSemiContinuation_preservesJoin⟩

theorem ExtendedPair.preservesJoin {p : PairData} (hp : ExtendedPair p) :
    PreservesJoin p.1 ∧ PreservesJoin p.2 := by
  induction hp with
  | seed hp => exact extendedPairSeeds_preservesJoin hp
  | post _ ih => exact ⟨post_preservesJoin ih.1, post_preservesJoin ih.2⟩
  | pre => exact ⟨pre_preservesJoin _, pre_preservesJoin _⟩
  | comp _ _ ih ih' => exact ⟨comp_preservesJoin ih.1 ih'.1, comp_preservesJoin ih'.2 ih.2⟩

theorem ExtendedPair.le_extendedPairs {p : PairData} (hp : ExtendedPair p) :
    Algebra.pair p.1 p.2 ≤ extendedPairs := hp.le_pairClosure

theorem generatedPairs_le_extendedPairs : generatedPairs ≤ extendedPairs :=
  (generatedPairs_le_iff_generated _).mpr (fun _ hp => hp.extended.le_extendedPairs)

theorem denote_extendedPairs : (Algebra.denote .extendedPairs : Behavior) = extendedPairs :=
  denote_pairClosure Term.extendedPairSeeds

theorem admissible_evalAt_identity_le_extended {s : Behavior}
    (h : Algebra.Admissible (evalAt (Algebra.denote .identity)) s) :
    Algebra.pair (evalAt (Algebra.denote .identity)) s ≤ extendedPairs :=
  (pair_mono le_rfl ((evalAt_identity_greatest_section s).mp h)).trans
    evalAt_identity_extended.le_extendedPairs

/-- Evaluation at any extended adjoint section has its whole admissible
class covered by the new finite aggregate. -/
theorem ExtendedPair.evalAt_section_le_extended {p : PairData} (hp : ExtendedPair p)
    (hgal : GaloisConnection (app p.1) (app p.2))
    (s : Behavior) (hs : Algebra.Admissible (evalAt p.2) s) :
    Algebra.pair (evalAt p.2) s ≤ extendedPairs := by
  let q : PairData := composePair
    (evalAt (Algebra.denote .identity), wideSemiContinuation) (prePair (postPair p))
  have hq : ExtendedPair q := evalAt_identity_extended.comp hp.post.pre
  have hret : q.1 = evalAt p.2 := congrArg Prod.fst (continuation_lift p)
  have hqgal : GaloisConnection (app q.1) (app q.2) :=
    galois_comp evalAt_identity_galois (galois_pre (galois_post hgal))
  have hs' : Algebra.Admissible q.1 s := by rw [hret]; exact hs
  have hb := (pair_mono le_rfl ((admissible_galois_right_iff hqgal s).mp hs')).trans
    hq.le_extendedPairs
  rwa [hret] at hb

end Observation.Behavior

theorem Observation.Completion.extendedPairs_sound :
    Completion.embed Behavior.extendedPairs ≤ Completion.A :=
  Completion.pairClosure_sound Term.extendedPairSeeds
    (fun _ h => Behavior.extendedPairSeeds_admissible h)

theorem Observation.Completion.ADefinable_of_extended_complete
    (hc : ∀ r s : Behavior, Algebra.Admissible r s →
      Algebra.pair r s ≤ Behavior.extendedPairs) : Completion.ADefinable :=
  Completion.ADefinable_of_pairClosure_complete Term.extendedPairSeeds
    (fun _ h => Behavior.extendedPairSeeds_admissible h) hc

end Hstar
