module

public import Hstar.Oracle.SingleEquivalence
public import Hstar.Oracle.ClassicalLists
import Hstar.Oracle.ShortExchange

/-! # Eleven unary clauses suffice for the local join and carrier presentations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Flat Mixed UnaryHorn
open Power (Env Ctx)
open Loop.Ground (scott)
variable {Γ : Ctx}

def core (a : Clause Unit) := rules ++ [a]

theorem reorder (a : Clause Unit) (xs : Presentation) (c : Mixed.Rule) :
    c ∈ Leibniz.extend (previous ++ (a :: xs)) ↔
    c ∈ Leibniz.extend (Leibniz.core a ++ xs) := by
  simp only [Leibniz.extend,previous,Leibniz.core,Leibniz.suffix,List.map_append,List.map_cons,
    List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil]
  tauto

theorem same (a : Clause Unit) (xs : Presentation) (p : Mixed.Fact) :
    Derives (Leibniz.extend (core a ++ xs)) p ↔ Derives (Leibniz.extend (Leibniz.core a ++ xs)) p := by
  have i := (Leibniz.extend_iff rules (a :: xs) [] p).trans
    ((exchange _ p).trans (Leibniz.extend_iff previous (a :: xs) [] p).symm)
  rw [List.append_nil,List.append_nil] at i
  rw [core,List.append_assoc,List.singleton_append]
  exact i.trans (permute (reorder a xs) p)

def carrier := Leibniz.extend (core Uniform.collectRule)
def localJoin := Leibniz.extend (core LocalJoin.collectRule)
def polar := Leibniz.extend (core Double.collectRule ++ [Double.separation])
def vanish := Leibniz.extend (core Annihilator.collectRule ++ [Double.separation])

theorem lengths : carrier.length = 20 ∧ localJoin.length = 20 ∧
    polar.length = 21 ∧ vanish.length = 21 := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem shape : (core LocalJoin.collectRule).length = 11 ∧
    (core LocalJoin.collectRule).all (fun x => Raw.restricted x && x.boundedBy 3 &&
      decide (x.equations = 0) && decide (x.inputs.length ≤ 2)) = true ∧
    (core LocalJoin.collectRule).map (fun x => x.boundedBy 2) =
      [true,true,true,false,true,true,false,true,true,true,true] := ⟨rfl,rfl,rfl⟩

theorem carrier_iff (p : Mixed.Fact) :
    Derives carrier p ↔ Derives Leibniz.carrier p := by
  have h := same Uniform.collectRule [] p
  rw [List.append_nil,List.append_nil] at h
  exact h

theorem carrier_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives carrier (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [carrier_iff]
  exact Leibniz.carrier_arithmetic p

theorem localJoin_iff (p : Mixed.Fact) :
    Derives localJoin p ↔ Derives Leibniz.localJoin p := by
  have h := same LocalJoin.collectRule [] p
  rw [List.append_nil,List.append_nil] at h
  exact h

theorem localJoin_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives localJoin (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [localJoin_iff]
  exact Leibniz.localJoin_arithmetic p

theorem polar_iff (p : Mixed.Fact) :
    Derives polar p ↔ Derives Leibniz.polar p := by
  have h := same Double.collectRule [Double.separation] p
  exact h

theorem polar_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives polar (.holds (Spell.target scott boxed p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [polar_iff]
  exact Leibniz.polar_arithmetic p

theorem vanish_iff (p : Mixed.Fact) :
    Derives vanish p ↔ Derives Leibniz.vanish p := by
  have h := same Annihilator.collectRule [Double.separation] p
  exact h

theorem vanish_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives vanish (.holds (Annihilator.Literal.target Delta.alphabet p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [vanish_iff]
  exact Leibniz.vanish_arithmetic p

end Single

end Hstar.Observation.Completion.Reflection
