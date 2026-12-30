module

public import Hstar.Oracle.ClassicalSwap
public import Hstar.Oracle.CounitFeedback
public import Hstar.Oracle.LocalJoinFeedback
public import Hstar.Oracle.PolarFeedback
public import Hstar.Oracle.AnnihilatorFeedback

/-! # Four exact reductions, including two lists with twelve unary rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Leibniz
open Mixed UnaryHorn
open Power (Env Ctx)
open Loop.Ground (scott)
variable {Γ : Ctx}

def suffix (a : Clause Unit) := [a,Pairs.fixed]
def core (a : Clause Unit) := compact ++ suffix a

def original (a : Clause Unit) :=
  [Rejection.rule .test,Rejection.rule .trans,Rejection.rule .pull,Rejection.rule .left,
   Rejection.rule .right,Rejection.rule .meet,Rejection.rule .intro,Rejection.rule .elim,
   Rejection.rule .stable,Rejection.rule .identity,Rejection.rule .replace,a,Pairs.fixed]

theorem reorder (a : Clause Unit) (c : Clause Unit) :
    c ∈ ordinary ++ suffix a ↔ c ∈ original a := by
  simp only [ordinary,base,shared,original,suffix,List.map_cons,List.map_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil]
  tauto

theorem reorder_all (a : Clause Unit) (l : Presentation) (c : Rule) :
    c ∈ extend (ordinary ++ (suffix a ++ l)) ↔ c ∈ extend (l ++ original a) := by
  have e (d : Clause Unit) : d ∈ ordinary ++ (suffix a ++ l) ↔ d ∈ l ++ original a := by
    rw [← List.append_assoc,List.mem_append,reorder,List.mem_append]
    exact or_comm
  simp only [extend,List.mem_append,List.mem_cons,List.mem_map,e]

theorem same (a : Clause Unit) (l : Presentation) (p : Mixed.Fact) :
    Derives (extend (compact ++ (suffix a ++ l))) p ↔ Derives (extend (l ++ original a)) p :=
  arithmetic (reorder_all a l) p

def carrier := extend (core Uniform.collectRule)
def localJoin := extend (core LocalJoin.collectRule)
def polar := extend (core Double.collectRule ++ [Double.separation])
def vanish := extend (core Annihilator.collectRule ++ [Double.separation])

theorem lengths : carrier.length = 21 ∧ localJoin.length = 21 ∧
    polar.length = 22 ∧ vanish.length = 22 := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem carrier_iff (p : Mixed.Fact) :
    Derives carrier p ↔ Derives Rejection.Feedback.short p := by
  have h := same Uniform.collectRule [] p
  rw [List.append_nil] at h
  exact h

theorem carrier_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives carrier (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [carrier_iff]
  exact Rejection.Feedback.short_arithmetic p

theorem localJoin_iff (p : Mixed.Fact) :
    Derives localJoin p ↔ Derives LocalJoin.Feedback.short p := by
  have h := same LocalJoin.collectRule [] p
  rw [List.append_nil] at h
  exact h

theorem localJoin_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives localJoin (.holds (Spell.target scott .j p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [localJoin_iff]
  exact LocalJoin.Feedback.short_arithmetic p

theorem polar_iff (p : Mixed.Fact) :
    Derives polar p ↔ Derives Double.Feedback.short p := by
  have h := same Double.collectRule [Double.separation] p
  rw [polar,core,List.append_assoc]
  exact h

theorem polar_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives polar (.holds (Spell.target scott boxed p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [polar_iff]
  exact Double.Feedback.short_arithmetic p

theorem vanish_iff (p : Mixed.Fact) :
    Derives vanish p ↔ Derives Annihilator.Feedback.short p := by
  have h := same Annihilator.collectRule [Double.separation] p
  rw [vanish,core,List.append_assoc]
  exact h

theorem vanish_arithmetic (p : Power.Source.Formula Γ) :
    let goal := Derives vanish (.holds (Annihilator.Literal.target Delta.alphabet p.encode))
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [vanish_iff]
  exact Annihilator.Feedback.short_arithmetic p

end Leibniz

end Flat

end Hstar.Observation.Completion.Reflection
