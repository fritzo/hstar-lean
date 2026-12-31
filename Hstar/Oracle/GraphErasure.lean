module

public import Hstar.Oracle.GraphTerms
public import Hstar.Oracle.GraphBinding
public import Hstar.Oracle.DiagonalCode

/-! # Check the executable terms against the sequent calculus -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Sequent Flat
open Delta (code Plain)
open Formal (first second push)
local notation "B" => basis Plain
local notation "Q" => Cell Plain
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
variable {n : Nat}

def tr (t : Term) : Plain := code t

def test (z x : Plain) :=
  Cell.eq ((B).sub ((B).hd ◆ (B).tl ◆ z) x) ((B).ci ◆ x)
def edge (z x y : Plain) :=
  let u := (B).bin (tr .b) ((B).ci ◆ y) ((B).hd ◆ z)
  Cell.eq ((B).bin (tr .j) ((B).ci ◆ x) u) u

def language : Graph.Language Plain where
  test := test
  edge := edge
  test_pull z x t := by simp only [test,Cell.eq_pull,(B).distribute,(B).assoc]
  edge_pull z x y t := by simp only [edge,Cell.eq_pull,Shallow.Basis.bin,(B).distribute,(B).assoc]

theorem erase_test (z x : Term) :
    erase (language.test (code z) (code x)) = code (domain z x) :=
  erase_eq ..

theorem erase_edge (z x y : Term) :
    erase (language.edge (code z) (code x) (code y)) = code (member z x y) :=
  erase_eq ..

theorem erase_iff (p q : Q) (t u : Term) (i : erase p = code t) (j : erase q = code u) :
    erase ((arrow p q).meet (arrow q p)) = code (push (Spell.imp t u) (Spell.imp u t)) := by
  rw [erase_meet,arrow,arrow,erase_neg,erase_neg,erase_meet,erase_meet,erase_neg,erase_neg,i,j]
  rfl

theorem extend_tr (v : Fin n → Term) :
    Graph.extend (fun i => tr (v i)) = fun i => tr (next v i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem erase_write (z : Term) (v : Fin n → Term) (p : Formula n) :
    erase (language.read (tr z) (fun i => tr (v i)) p) = code (write z v p) := by
  induction p generalizing z with
  | eq => exact erase_eq ..
  | mem => exact erase_edge ..
  | neg _ ih =>
    erw [Graph.Language.read,erase_neg,ih]
    rfl
  | and _ _ ih jh =>
    erw [Graph.Language.read,erase_meet,ih,jh]
    rfl
  | or _ _ ih jh =>
    erw [Graph.Language.read,Graph.either,erase_neg,erase_meet,erase_neg,erase_neg,ih,jh]
    rfl
  | imp _ _ ih jh =>
    erw [Graph.Language.read,arrow,erase_neg,erase_meet,erase_neg,ih,jh]
    rfl
  | iff _ _ ih jh => exact erase_iff _ _ _ _ (ih z v) (jh z v)
  | all p ih =>
    erw [Graph.Language.read,erase_all,arrow,erase_neg,erase_meet,erase_neg]
    erw [erase_test (z.comp second) first,extend_tr,ih (z.comp second) (next v)]
    rfl
  | ex p ih =>
    erw [Graph.Language.read,erase_neg,erase_all,arrow,erase_neg,erase_meet,erase_neg,erase_neg]
    erw [erase_test (z.comp second) first,extend_tr,ih (z.comp second) (next v)]
    rfl

def query (z : Term) (p : Sentence) :=
  language.read (tr z) (fun i => tr (Fin.elim0 i)) p

def premises (z : Term) : List Sentence → Q
  | [] => language.test (code z) (code (seed z))
  | p :: t => (query z p).meet (premises z t)

theorem erase_state (z : Term) (p : Sentence) : erase (query z p) = code (state z p) :=
  erase_write z Fin.elim0 p

theorem erase_model (z : Term) (t : List Sentence) :
    erase (premises z t) = code (model z t) := by
  induction t with
  | nil => exact erase_test ..
  | cons p t ih => rw [premises,erase_meet,erase_state,ih]; rfl

end Hstar.Observation.Completion.Reflection.Direct
