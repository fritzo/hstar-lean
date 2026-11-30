module

public import Hstar.GenericABind.Dominance
public import Hstar.FinitePayloadCost

/-! The remaining balanced case is reduced to a finite symbolic
payload cover that preserves the concrete input demands. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

structure PayloadCover (r sec : Code) (fuel next : Nat) (x : Expr 0) (c : Code) where
  count : Nat
  template : HeadExpr (Fin count)
  payloads : Fin count → Code
  bound : ∀ env : Fin count → Behavior, template.eval env ≤ app (ofCode sec) (payloadJoin env)
  retains : CostDemand (fuel - 1) c (template.instantiate payloads)
  exposes : ∀ i, ∃ (mid : Nat) (z : List Nat) (payload : Expr 0) (fields : List (Expr 0)),
    Exposes next x [] mid ⟨z, some (.sec 0), payload :: fields⟩ ∧ fields.length = z.length ∧
      FlatCode (PairAtoms r sec) (payload.round z) (payloads i)

def BalancedPayloadCoverage : Prop :=
  ∀ (r sec : Code), Algebra.Admissible (ofCode r) (ofCode sec) →
    ∀ fuel, (∀ k, k < fuel → FlatCode.LiftAt (PairAtoms r sec) k) →
      ∀ (next : Nat) (x : Expr 0) (c : Code) (xs : List (Expr 0)) (cs : List Code) (pad : Nat),
        FlatCode (PairAtoms r sec) x c → List.Forall₂ (FlatCode (PairAtoms r sec)) xs cs →
        (∀ y : Expr 0, x ≠ .app (.atom (.sec 0)) y) → BalancedInput next x →
        Within fuel r (c :: (cs ++ List.replicate pad .top)) →
          Nonempty (PayloadCover r sec fuel next x c)

theorem balanced_retraction_of_payload_coverage (cover : BalancedPayloadCoverage) :
    BalancedRetractionStep := by
  intro r sec hadm fuel ih next x c xs cs pad hx hxs hlit hbal hw
  obtain ⟨w⟩ := cover r sec hadm fuel ih next x c xs cs pad hx hxs hlit hbal hw
  obtain ⟨cost, hcost, hrun⟩ := (CostDemand.refl fuel r).observe
    (.cons w.retains (CostDemand.list_refl _ _)) hw
  obtain ⟨i, subcost, hsubcost, hsubrun⟩ :=
    admissible_payload_cover_cost r sec hadm w.template w.bound w.payloads hrun
  obtain ⟨mid, z, payload, fields, he, hlen, hflat⟩ := w.exposes i
  obtain ⟨last, h, hnext⟩ := ih subcost (Nat.lt_of_lt_of_le hsubcost hcost)
    mid (payload.round z) (w.payloads i) xs cs pad hflat hxs hsubrun
  exact ⟨last, h, .payload he hlen hnext⟩

theorem dominance_of_payload_coverage (cover : BalancedPayloadCoverage) : Dominance :=
  dominance_of_balanced_retraction (balanced_retraction_of_payload_coverage cover)

end Hstar.GenericABind
