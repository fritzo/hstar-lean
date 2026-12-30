module

public import Hstar.Oracle.MixedModel
public import Hstar.Oracle.NativeBound
import Hstar.Oracle.NativeRead
import Hstar.Oracle.FlatTruth
import Hstar.Oracle.FlatGround
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.SwitchModel

/-! # A model of simultaneous equality and unary deductions on native programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Exchange
open Mixed UnaryHorn
open Delta (alphabet code red)
open LocalData (evaluate)
open Loop.Ground (conversion scott_decoder scott_valid scott)
open Power (Ctx Env)
open Shallow.Basis (concrete)
open DataTerms (value)
theorem validOrbit : alphabet.OrbitValid := Loop.Ground.valid scott_valid scott_decoder
local notation "ev" => evaluate validOrbit
local notation "B" => Sequent.basis (LocalData.Syntax alphabet)
local notation "conj" => Shallow.Basis.push B
local notation "atom" => Shallow.Basis.atom B

def meaning (z : Completion) :=
  ∃ p q, z = concrete.push p q ∧ Seq p q

theorem push_iff (p q : Completion) : meaning (concrete.push p q) ↔ Seq p q := by
  refine ⟨?_,fun i => ⟨_,_,rfl,i⟩⟩
  rintro ⟨x,y,e,i⟩
  have a := congrArg (concrete.dot concrete.hd) e
  have b := congrArg (concrete.dot concrete.tl) e
  rw [concrete.hd_push,concrete.hd_push] at a
  rw [concrete.tl_push,concrete.tl_push] at b
  rwa [a,b]

theorem reads : Raw.relation (a := alphabet) (fun _ z => meaning (ev z)) =
    valid validOrbit := by
  funext p q
  apply propext
  change meaning (ev (conj p q)) ↔ Seq (ev p) (ev q)
  rw [evaluate_push,push_iff]

theorem base : Models meaning (lift Native.Bound.theory) := by
  apply model_lift (a := LocalData.tags alphabet) ev (fun _ => rfl)
  · exact fun _ _ h => (conversion scott_decoder _ _).mpr h
  · exact fun _ j => (Native.Bound.bounds j).2.2.1
  change Closed Native.Bound.rules (a := LocalData.tags alphabet) _
  rw [Native.Bound.closed_iff red.computes,Native.closed_iff]
  rw [reads]
  exact Native.model validOrbit

theorem seq (p q : Term) :
    meaning (value (Formal.push p q)) ↔ valid validOrbit (code p) (code q) := by
  change meaning (ev (conj (code p) (code q))) ↔ _
  rw [evaluate_push,push_iff]
  rfl

variable {Γ : Ctx}

theorem exactly (p : Power.Source.Formula Γ) :
    meaning (value (Spell.target scott .j p.encode)) ↔ ∀ ρ : Env Γ, p.trueAt ρ := by
  rw [Ground.target_setup (d := [])]
  change meaning (ev (code (Spell.target alphabet .j p.encode))) ↔ _
  have e : code (Spell.target alphabet .j p.encode) = _ := Spell.target_eq (a := alphabet) (op := .j) p.encode
  rw [e,evaluate_push,push_iff]
  exact source_iff validOrbit Loop.Ground.scott_domain p

end Exchange

end Flat

end Hstar.Observation.Completion.Reflection
