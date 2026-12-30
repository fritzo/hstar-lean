module

public import Hstar.Oracle.UniformBound
import Hstar.Oracle.ParametricModel
public import Hstar.Oracle.MixedExchange
public import Hstar.Oracle.ShortBasis
public import Hstar.Oracle.ShortQuotient
import Hstar.Oracle.ShortExchange
import Hstar.Oracle.UniformRead

/-! # Program equality and one-parameter comprehension in the same calculus
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform.Feedback
open Mixed UnaryHorn
open Delta (alphabet red)
open LocalData (evaluate)
open Loop.Ground (conversion scott_decoder scott)
open Power (Ctx Env)
open Exchange (reads reflect reflect_sound validOrbit exactly)
local notation "ev" => evaluate validOrbit
theorem base : Models Exchange.meaning (lift Uniform.Bound.theory) := by
  apply model_lift (a := LocalData.tags alphabet) ev (fun _ => rfl)
  · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
  · exact fun _ j => (Uniform.Bound.bounds j).2.2.1
  change Closed Uniform.Bound.rules (a := LocalData.tags alphabet) _
  rw [Uniform.Bound.closed_iff red.computes,Uniform.closed_iff]
  rw [reads]
  exact Uniform.model validOrbit

def rules := reflect :: lift Uniform.Bound.theory

theorem length : rules.length = 23 := rfl
theorem model : Models Exchange.meaning rules := base.cons reflect_sound

variable {r : List Rule} {Γ : Ctx}

theorem arithmetic_of (i : lift Uniform.Bound.theory ⊆ r) (m : Models Exchange.meaning r)
    (p : Power.Source.Formula Γ) :
    let goal := Derives r (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  exact ⟨fun j => (of_unary (l := Uniform.Bound.theory)
    ((Uniform.Bound.arithmetic p).1 j)).weaken i,
    fun j => (exactly p).mp (j.sound m)⟩

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives rules (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  arithmetic_of (List.subset_cons_of_subset _ (List.Subset.refl _)) model p

def common := reflect :: (Mixed.base ++ Uniform.Bound.rules.map plain)
def short := given Audit.Short.law ++ common

theorem rearrange (p : Fact) :
    Derives (given Audit.Basis.law ++ common) p ↔ Derives rules p := by
  apply permute
  intro c
  change c ∈ given Audit.Basis.law ++ common ↔
    c ∈ reflect :: ((Mixed.base ++ given Audit.Basis.law) ++ Uniform.Bound.rules.map plain)
  simp only [common,List.mem_append,List.mem_cons]
  tauto

theorem short_iff (p : Fact) : Derives short p ↔ Derives rules p := by
  have h : Mixed.base ⊆ common := fun _ i => .tail _ (List.mem_append_left _ i)
  exact (Mixed.swap h p).trans (rearrange p)

theorem short_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives short (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [short_iff]
  exact arithmetic p

end Uniform.Feedback

end Flat

end Hstar.Observation.Completion.Reflection
