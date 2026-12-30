module

public import Hstar.Oracle.TwinSentence
public import Hstar.Oracle.AnnihilatorFeedback
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.OrbitData
public import Hstar.Oracle.TwinModel

/-! # Deleting separation loses a single instance of arithmetic comprehension
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Sequent Shallow
open Flat (erase Bare evaluate_atom evaluate_push evaluate_all evaluate_negative)
open Flat.Exchange (validOrbit)
open Flat.Annihilator (zeroSorts)
open Delta (alphabet code Plain Program)
open LocalData (evaluate)
open Shallow.Basis (concrete)
local notation "ev" => evaluate validOrbit
local notation "B" => Sequent.basis Program
local notation "G" => zeroSorts alphabet
local notation "L" => Sorts.lang G
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "Q" => Cell Plain
local notation "Z" => DataTerms.value alphabet.z
local notation "N" => DataTerms.value alphabet.s

open Mixed
open Flat.Annihilator.Literal (target)
local notation "run" => Generation.run Z N
def vector (i : Bool) : Two := fun j => run (if i = j then 1 else 0)

theorem vector_data (i : Bool) : Data (vector i) := fun _ => ⟨_,rfl⟩

theorem vector_ne (i : Bool) : vector i ≠ initial := by
  intro e
  have j : run 1 = run 0 := by
    have t := congrFun e i
    rw [vector,ite_eq_left rfl] at t
    exact t
  exact Nat.one_ne_zero (validOrbit.toOrbitSplit.injective j)

theorem no_name (p : Two) : ¬ names p := by
  intro h
  have u (i : Bool) : accepts (vector i) p :=
    (h _ (vector_data i)).mpr (vector_ne i)
  have k : accepts initial p := by
    funext i
    cases i
    · exact congrFun (u true) false
    · exact congrFun (u false) true
  have d : Data initial := fun _ => ⟨0,rfl⟩
  exact (h initial d).mp k rfl

def goal := Fact.holds (target alphabet sentence.encode)

theorem fails : ¬ TrueIn meaning goal := by
  intro i
  change meaning (ev (code (target alphabet sentence.encode))) at i
  have j : code (target alphabet sentence.encode) = _ :=
    Flat.Annihilator.Literal.target_eq alphabet sentence.encode
  rw [j,evaluate_push,push_iff] at i
  let e := initial
  have t := i.apply (e := e) ((Decodes.holds (truth e)).mpr trivial)
  obtain ⟨p,h⟩ := (Decodes.holds (meaning_at e)).mp t
  exact no_name p h

theorem missing : ¬ Derives short goal := fun i => fails (sound i)

theorem derived : Derives Flat.Annihilator.Feedback.short goal :=
  (Flat.Annihilator.Feedback.short_arithmetic sentence).1 proof

theorem deletion :
    Flat.Annihilator.Feedback.short = given Audit.Short.law ++
      (Flat.Exchange.reflect :: (Mixed.base ++ (plain Flat.Double.separation :: core.map plain))) ∧
    short = given Audit.Short.law ++ (Flat.Exchange.reflect :: (Mixed.base ++ core.map plain)) ∧
    Derives Flat.Annihilator.Feedback.short goal ∧ ¬ Derives short goal :=
  ⟨rfl,rfl,derived,missing⟩
end Twin

end Hstar.Observation.Completion.Reflection
