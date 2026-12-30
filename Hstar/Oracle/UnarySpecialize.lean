module

public import Hstar.Oracle.UnaryKnown
import Hstar.Oracle.BoardCompile

/-! # Specializing the existence clause at any fixed rank

At a chosen rank the only remaining parameter is the query body.
The finite rank calculation disappears from the premises.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board.Unary
open Reflection.Finite Sequent
variable {a : Alphabet} {put : Program a → Program a → Program a}
local notation "U" => Program a
local notation "G" => guardCell a

def instanceKey (a : Alphabet) (n : ℕ) (x : Program a) :=
  (denial (send (agreement (guardCell a) ⟨n,x⟩))).neg.key

theorem specialize (h : Faithful put) (v : a.Valid) (n : ℕ) (x : U) :
    Known put (instanceKey a n x) := by
  let q : Cell U := ⟨n,x⟩
  have m : Marked put (send q).index := (marked_iff h _).mpr ((Table.marked_iff v _).mpr (good q))
  have b : Check put (send G) (send q) (send (agreement G q)) :=
    (check_iff h _ _ _).mpr ((Table.check_iff v _ _ _).mpr (agreementRule G q))
  exact @Known.collect a put (send q) (send (agreement G q)) m b

theorem unpaired (n : ℕ) (x : Program ordered) :
    Known pairKey (instanceKey ordered n x) :=
  specialize ordered_pair ordered_valid n x

end Hstar.Observation.Completion.Reflection.Board.Unary
