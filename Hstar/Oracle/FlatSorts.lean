module

public import Hstar.Oracle.FlatShape
public import Hstar.Oracle.LoopStream
public import Hstar.Oracle.SequentSorts

/-! # The callback data test and membership by fixed points without ranks -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Flat
open Sequent
open Reflection.Finite (Alphabet)
open LocalData (Syntax term)

def sorts (a : Alphabet) (op : Term) : Sorts (Bare (Syntax a)) where
  data := Cell.eq (U := Bare (Syntax a)) (term a (Loop.stream a).observer)
    (term a (.app .c .identity))
  sets := trivialQ _
  mem := {
    test := fun x y => Cell.eq ((basis (Bare (Syntax a))).bin (term a op) x y) y
    action := by
      intro x y t
      erw [Cell.eq_pull,(basis (Bare (Syntax a))).bin_dot] }

end Hstar.Observation.Completion.Reflection.Flat
