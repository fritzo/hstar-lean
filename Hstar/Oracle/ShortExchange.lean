module

public import Hstar.Oracle.ShortQuotient
public import Hstar.Oracle.MixedExchange
public import Hstar.Oracle.ShortBasis
import Hstar.Oracle.ShortExact

/-! # Changing the closed equations preserves all ground facts after arbitrary additions
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open Audit
variable {r : List Rule}

theorem bases (h : base ⊆ r) :
    (∀ c ∈ given Short.law, Admits r c) ↔ ∀ c ∈ given Basis.law, Admits r c := by
  let _ := algebra h
  rw [given_iff h,given_iff h]
  exact Short.valid_iff (Program r)

/-- The remaining rules can have both equality and unary conclusions. -/
theorem swap (h : base ⊆ r) (p : Fact) :
    Derives (given Short.law ++ r) p ↔ Derives (given Basis.law ++ r) p := by
  constructor <;> apply replay <;> intro c m
  · rcases List.mem_append.mp m with a|a
    · have d : base ⊆ given Basis.law ++ r := fun _ i => List.mem_append_right _ (h i)
      exact (bases d).mpr (fun _ i => admit_member (List.mem_append_left _ i)) c a
    exact admit_member (List.mem_append_right _ a)
  rcases List.mem_append.mp m with a|a
  · have d : base ⊆ given Short.law ++ r := fun _ i => List.mem_append_right _ (h i)
    exact (bases d).mp (fun _ i => admit_member (List.mem_append_left _ i)) c a
  exact admit_member (List.mem_append_right _ a)

theorem permute {s : List Rule} (h : ∀ c, c ∈ r ↔ c ∈ s) (p : Fact) :
    Derives r p ↔ Derives s p :=
  ⟨Derives.weaken (fun _ => (h _).mp),Derives.weaken (fun _ => (h _).mpr)⟩

end Mixed
namespace Flat.Exchange
open Mixed
open Power (Ctx Env)
open Loop.Ground (scott)

def common := reflect :: (Mixed.base ++ Native.Bound.rules.map plain)
def short := given Audit.Short.law ++ common

theorem rearrange (p : Fact) :
    Derives (given Audit.Basis.law ++ common) p ↔ Derives rules p := by
  apply permute
  intro c
  change c ∈ given Audit.Basis.law ++ common ↔
    c ∈ reflect :: ((Mixed.base ++ given Audit.Basis.law) ++ Native.Bound.rules.map plain)
  simp only [common,List.mem_append,List.mem_cons]
  tauto

theorem short_iff (p : Fact) : Derives short p ↔ Derives rules p := by
  have h : Mixed.base ⊆ common := fun _ i => .tail _ (List.mem_append_left _ i)
  exact (Mixed.swap h p).trans (rearrange p)

theorem short_arithmetic {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let goal := Derives short (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [short_iff]
  exact arithmetic p

end Flat.Exchange

end Hstar.Observation.Completion.Reflection
