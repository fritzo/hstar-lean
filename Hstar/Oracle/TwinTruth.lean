module

public import Hstar.Oracle.AnnihilatorPrinciple
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.FlatSound
public import Hstar.Oracle.MixedNative
public import Hstar.Oracle.TwinMeaning
import Hstar.Oracle.TwinSequents

/-! # Reading arithmetic statements over pairs of independent inputs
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

def Judges (p : Q) (e : Two) (A : Prop) := Decodes (act (ev (erase p)) e) A

variable {p q : Cell Plain} {e : Two} {A B' : Prop}

theorem Judges.atom (x y : Program) (e : Two) :
    Judges (Cell.eq x y) e (act (ev x) e = act (ev y) e) := by
  erw [Judges,Flat.erase_eq (U := Program) x y,evaluate_atom]
  exact decodes_atom _ _ _

theorem Judges.meet (i : Judges p e A) (j : Judges q e B') :
    Judges (p.meet q) e (A ∧ B') := by
  rw [Judges,Flat.erase_meet,evaluate_push]
  exact decodes_push i j

theorem Judges.imp (i : Judges p e A) (j : Judges q e B') :
    Judges (arrow p q) e (A → B') := by
  rw [Judges,Flat.erase_arrow,Flat.eval_implies]
  rw [show (A → B') = (¬ (A ∧ ¬ B')) from propext (by tauto)]
  exact decodes_neg (decodes_push i (decodes_neg j))

theorem Judges.all {F : Two → Prop} (i : ∀ x, Judges p (mk x e) (F x)) :
    Judges p.all e (∀ x, F x) := by
  rw [Judges,Flat.erase_all,evaluate_all,evaluate_negative]
  rw [show (∀ x, F x) = (∀ x, ¬ ¬ F x) from propext (by simp)]
  exact decodes_all (F := fun x => ¬ F x) fun x => decodes_neg (i x)

theorem Judges.head {x : Two} (i : Judges p x A) : Judges (p.pull hd) (mk x e) A := by
  erw [Judges,Flat.erase_pull (U := Program) _ hd,LocalData.evaluateDot,Flat.eval_hd]
  change Decodes (act (concrete.dot _ concrete.hd) _) _
  rw [dot_at,hd_pair]
  exact i

theorem Judges.bound {D F : Two → Prop} (i : ∀ x, Judges p x (D x))
    (j : ∀ x, Judges q (mk x e) (F x)) :
    Judges (Sequent.bound p q) e (∀ x, D x → F x) :=
  Judges.all fun x => (i x).head.imp (j x)

theorem truth (e : Two) : Judges (trivialQ Plain) e True := by
  have i := Judges.atom ((B).ap (B).k (B).bot) ((B).ap (B).k (B).bot) e
  rw [eq_self] at i
  exact i

theorem fail (e : Two) : Judges (absurdQ Plain) e False := by
  have i : erase (absurdQ Plain) = Flat.failure Program := Flat.erase_eq (U := Program) _ _
  rw [Judges,i,Flat.eval_failure]
  exact decodes_fail e

def Data (x : Two) := ∀ i, ∃ n, Generation.run Z N n = x i
def initial : Two := fun _ => Z

theorem data (x : Two) : Judges (G).data x (Data x) := by
  let u := code (Loop.stream alphabet).observer
  let v := code (.app .c .identity)
  have h : Data x ↔ act (ev u) x = act (ev v) x := by
    rw [Data,funext_iff]
    apply forall_congr'
    intro i
    have a := (Flat.data_at validOrbit (x i)).symm
    rw [Flat.data,evaluate_atom,Flat.holds_atom] at a
    exact a
  rw [propext h]
  exact Judges.atom u v x
end Twin

end Hstar.Observation.Completion.Reflection
