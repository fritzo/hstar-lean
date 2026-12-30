module

public import Hstar.Oracle.UnaryProof
public import Hstar.Oracle.SearchEquations

/-! # Curried pairing for the two unary predicates

Two projection conversions justify the shorter keys. The constructor
is a closed term, applied twice with ordinary application.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite DataTerms Shallow
open Shallow.Basis (hd_pair tl_pair)
open Formal (first second)
local infixl:70 " ▹ " => Term.app
variable {a : Alphabet}
local notation "U" => Program a

def pairKey (x y : U) : U := ap (ap (code a .pair) x) y

inductive Additional (a : Alphabet) : Term → Term → Prop where
  | old {x y} : a.extra x y → Additional a x y
  | fst (x y) : Additional a (first ▹ (Term.pair ▹ x ▹ y)) x
  | snd (x y) : Additional a (second ▹ (Term.pair ▹ x ▹ y)) y

def paired (a : Alphabet) := { a with extra := Additional a }

theorem paired_valid (v : a.Valid) : (paired a).Valid := by
  refine ⟨v.toSplits,?_⟩
  intro x y d
  cases d with
  | old e => exact v.sound e
  | fst => rw [value_app,Merge.value_first,value_app,value_app]; exact hd_pair _ _
  | snd => rw [value_app,Merge.value_second,value_app,value_app]; exact tl_pair _ _

theorem pair_faithful (a : Alphabet) : Faithful (pairKey (a := paired a)) := by
  have l (x y : Program (paired a)) : ap (code (paired a) first) (pairKey x y) = x :=
    Quotient.inductionOn₂ x y fun u w => (code_eq _ _ _).mpr (.extra (Additional.fst u w))
  have r (x y : Program (paired a)) : ap (code (paired a) second) (pairKey x y) = y :=
    Quotient.inductionOn₂ x y fun u w => (code_eq _ _ _).mpr (.extra (Additional.snd u w))
  intro x y u w e
  exact ⟨(l x y).symm.trans ((congrArg _ e).trans (l u w)),
    (r x y).symm.trans ((congrArg _ e).trans (r u w))⟩

def selected := paired Experiment.alphabet

theorem selected_valid : selected.Valid := paired_valid Experiment.valid

open Power (Ctx Pred)

theorem paired_full {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Judgment pairKey (pairKey (send (Sequent.context (guardCell selected) Γ)).key
      (send (output selected p)).key) :=
  full (pair_faithful _) selected_valid d

theorem paired_iff (x y : Program selected) :
    Judgment pairKey (pairKey x y) ↔ Infer x y :=
  fact_iff (pair_faithful _) selected_valid x y

end Hstar.Observation.Completion.Reflection.Board.Unary
