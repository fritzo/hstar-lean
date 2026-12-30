module

public import Hstar.Oracle.TwinTruth
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TwinWitness

/-! # An explicit arithmetic comprehension instance fails on the direct square
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Sequent Shallow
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


open Power.Base (num sets)
def nonzero : Power.Source.Formula [num] := .neg (.eq (.var .here) .zero)
def sentence := Power.Source.collect (Γ := []) nonzero
def proof : Power.Source.Proof [] sentence := (Power.Source.Axiom.comprehend nonzero).close

def accepts (x p : Two) := call p x = bottom
def names (p : Two) := ∀ x, Data x → (accepts x p ↔ x ≠ initial)

theorem at_zero (x e : Two) :
    Judges (Cell.eq (U := Plain) hd (B).zeroT) (mk x e) (x = initial) := by
  have j := Judges.atom hd (B).zeroT (mk x e)
  rw [Flat.eval_hd,hd_pair,Basis.zeroT,Flat.eval_ap] at j
  have k : act (app (ev (B).k) (ev (B).zero)) (mk x e) = initial :=
    funext fun i => k_apply Z ((mk x e) i)
  rwa [k] at j

theorem at_member (x p e : Two) :
    Judges (zeros (U := Plain) hd ((B).dot hd tl)) (mk x (mk p e)) (accepts x p) := by
  let a := (B).sub ((B).dot hd tl) hd
  have j := Judges.atom a ((B).ap (B).k (B).bot) (mk x (mk p e))
  have h : act (ev a) (mk x (mk p e)) = call p x := by
    unfold a
    rw [Flat.eval_sub,LocalData.evaluateDot,Flat.eval_hd,Flat.eval_tl]
    funext i
    change app (concrete.sub _ _) (pair (x i) (pair (p i) (e i))) = _
    rw [Flat.Double.sub_at,comp_apply,Shallow.Basis.hd_pair,Shallow.Basis.tl_pair,
      Shallow.Basis.hd_pair]
    rfl
  have k : act (ev ((B).ap (B).k (B).bot)) (mk x (mk p e)) = bottom := by
    rw [Flat.eval_ap,show ev (B).bot = embed (⊥ : Behavior) from DataTerms.value_bot]
    exact funext fun i => k_apply _ ((mk x (mk p e)) i)
  rw [h,k] at j
  exact j

def check : Q := iffQuery (zeros hd ((B).dot hd tl)) (arrow (Cell.eq hd (B).zeroT) (absurdQ Plain))

theorem body (p e : Two) : Judges (bound (G).data check) (mk p e) (names p) := by
  apply Judges.bound (D := Data) (F := fun x => accepts x p ↔ x ≠ initial) data
  intro x
  have m := at_member x p e
  have n := (at_zero x (mk p e)).imp (fail _)
  rw [iff_iff_implies_and_implies]
  exact (m.imp n).meet (n.imp m)

def claim := arrow (bound (trivialQ Plain) (arrow (bound (G).data check) (absurdQ Plain))) (absurdQ Plain)

theorem claim_eq : (L).translate sentence.encode = claim := by
  simp only [sentence,nonzero,Power.Source.collect,Power.Source.Formula.encode,
    Power.Source.Object.encode,Power.Source.Formula.rename,Power.Source.Object.rename,
    Power.someOf,Power.iffOf,Power.neg,Language.translate,Power.upRen,transNum,proj]
  rfl

theorem meaning_at (e : Two) :
    Judges ((L).translate sentence.encode) e (∃ p, names p) := by
  have i : Judges (bound (trivialQ Plain) (arrow (bound (G).data check) (absurdQ Plain))) e
      (∀ p, True → names p → False) :=
    Judges.bound (D := fun _ => True) (F := fun p => names p → False) truth
      fun p => (body p e).imp (fail _)
  rw [claim_eq,show (∃ p, names p) = ((∀ p, True → names p → False) → False)
    from propext (by simp)]
  exact i.imp (fail _)
end Twin

end Hstar.Observation.Completion.Reflection
