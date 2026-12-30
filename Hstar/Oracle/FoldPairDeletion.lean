module

public import Hstar.Oracle.TwinDeletion
public import Hstar.Oracle.FoldPairTransfer
import Hstar.Oracle.FoldPairModel

/-! # The separation law remains independent with two variables
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace FoldPair
open Flat UnaryHorn Mixed
open Shallow.Basis (concrete)
open LocalData (evaluate evaluateDot)
open Flat.Exchange (reflect validOrbit)
local notation "ev" => evaluate validOrbit
local notation "pred" => fun (_ : Unit) z => Twin.meaning (ev z)

theorem twin_project : unpair (pred) := by
  intro z i
  obtain ⟨x,y,e,j⟩ := i
  erw [Twin.reads]
  unfold Twin.valid
  erw [evaluateDot,evaluateDot,eval_hd,eval_tl,e]
  change Twin.Seq (concrete.dot concrete.hd (concrete.push x y))
    (concrete.dot concrete.tl (concrete.push x y))
  rwa [concrete.hd_push,concrete.tl_push]

def without (b : Bool) := Leibniz.extend (core b Annihilator.collectRule)

theorem countermodel {b : Bool} {p : Mixed.Fact} (i : Derives (without b) p) :
    TrueIn Twin.meaning p := by
  have s : (core b Annihilator.collectRule).all small = true := by cases b <;> rfl
  exact sound Twin.reflect_sound s (restore Twin.closed (fun _ => twin_project)) i

theorem deletion (b : Bool) :
    vanish b = Leibniz.extend (core b Annihilator.collectRule ++ [Double.separation]) ∧
    without b = Leibniz.extend (core b Annihilator.collectRule) ∧
    Derives (vanish b) Twin.goal ∧ ¬ Derives (without b) Twin.goal :=
  ⟨rfl,rfl,(vanish_arithmetic b Twin.sentence).1 Twin.proof,
    fun i => Twin.fails (countermodel i)⟩

end FoldPair

end Hstar.Observation.Completion.Reflection
