module

public import Hstar.Oracle.PolarGround
import Hstar.Oracle.PolarClosed
public import Hstar.Oracle.MixedExchange
import Hstar.Oracle.FlatGround
import Hstar.Oracle.FlatTruth
public import Hstar.Oracle.ShortBasis
public import Hstar.Oracle.ShortQuotient
import Hstar.Oracle.ShortExchange

/-! # Double orthogonality with feedback into ordinary program equality
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double.Feedback
open Mixed UnaryHorn
open Delta (alphabet)
open LocalData (evaluate)
open Loop.Ground (conversion scott_decoder scott)
open Power (Ctx Env)
open Exchange (reflect reflect_sound validOrbit)
local notation "ev" => evaluate validOrbit

theorem base : Models Exchange.meaning (lift Double.theory) := by
  apply model_lift (a := LocalData.tags alphabet) ev (fun _ => rfl)
  · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
  · exact fun _ j => (Double.bounds j).2.2.1
  · exact Double.closed

def rules := reflect :: lift Double.theory

theorem length : rules.length = 23 := rfl
theorem model : Models Exchange.meaning rules := base.cons reflect_sound

variable {r : List Rule} {Γ : Ctx}

theorem exactly (p : Power.Source.Formula Γ) :
    Exchange.meaning (DataTerms.value (Spell.target scott boxed p.encode)) ↔
      ∀ ρ : Env Γ, p.trueAt ρ := by
  rw [Ground.target_setup (d := [])]
  change Exchange.meaning (ev (Delta.code (Spell.target alphabet boxed p.encode))) ↔ _
  have e : Delta.code (Spell.target alphabet boxed p.encode) = _ :=
    Spell.target_eq (a := alphabet) (op := boxed) p.encode
  rw [e,evaluate_push,Exchange.push_iff]
  exact source_iff validOrbit (Loop.boxed validOrbit) p

theorem arithmetic_of (i : lift Double.theory ⊆ r) (m : Models Exchange.meaning r)
    (p : Power.Source.Formula Γ) :
    let goal := Derives r (.holds (Spell.target scott boxed p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  exact ⟨fun j => (of_unary (l := Double.theory)
    (Double.source j)).weaken i,
    fun j => (exactly p).mp (j.sound m)⟩

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives rules (.holds (Spell.target scott boxed p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  arithmetic_of (List.subset_cons_of_subset _ (List.Subset.refl _)) model p

def common := reflect :: (Mixed.base ++ Double.rules.map plain)
def short := given Audit.Short.law ++ common

theorem rearrange (p : Fact) :
    Derives (given Audit.Basis.law ++ common) p ↔ Derives rules p := by
  apply permute
  intro c
  change c ∈ given Audit.Basis.law ++ common ↔
    c ∈ reflect :: ((Mixed.base ++ given Audit.Basis.law) ++ Double.rules.map plain)
  simp only [common,List.mem_append,List.mem_cons]
  tauto

theorem short_iff (p : Fact) : Derives short p ↔ Derives rules p := by
  have h : Mixed.base ⊆ common := fun _ i => .tail _ (List.mem_append_left _ i)
  exact (Mixed.swap h p).trans (rearrange p)

theorem short_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives short (.holds (Spell.target scott boxed p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [short_iff]
  exact arithmetic p

end Double.Feedback

end Flat

end Hstar.Observation.Completion.Reflection
