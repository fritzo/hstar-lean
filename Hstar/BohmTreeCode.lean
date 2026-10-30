module

public import Hstar.TreeCode

/-! # Scott tree codes for computed finite normal forms

Only normalizer-produced trees are consumed through this interface. No
semantic equality or normalization test is hidden in the encoding.
-/

@[expose] public section

namespace Hstar.TreeCode

mutual

def bohm {n : Nat} : Bohm n → QuotedTree
  | .bot => tag 0
  | .top => tag 1
  | .join a b => tag 2 (.node (bohm a) (bohm b))
  | .lam b => tag 3 (bohm b)
  | .kon b => tag 4 (bohm b)
  | .head v args => tag 5 (.node (nat v.val) (bohmArgs args))

def bohmArgs {n : Nat} : BohmArgs n → QuotedTree
  | .nil => .leaf
  | .cons b bs => .node (bohm b) (bohmArgs bs)

end

theorem bohmArgs_eq_list {n : Nat} (bs : BohmArgs n) : bohmArgs bs = list bohm bs.elems :=
  match bs with
  | .nil => rfl
  | .cons b bs => congrArg (QuotedTree.node (bohm b)) (bohmArgs_eq_list bs)

theorem bohmArgs_append {n : Nat} (as bs : BohmArgs n) :
    bohmArgs (as.append bs) = list bohm (as.elems ++ bs.elems) := by
  cases as with
  | nil => exact bohmArgs_eq_list bs
  | cons a as => exact congrArg (QuotedTree.node (bohm a)) (bohmArgs_append as bs)

theorem bohmArgs_snoc {n : Nat} (as : BohmArgs n) (b : Bohm n) :
    bohmArgs (as.snoc b) = list bohm (as.elems ++ [b]) := by
  cases as with
  | nil => rfl
  | cons a as => exact congrArg (QuotedTree.node (bohm a)) (bohmArgs_snoc as b)

end Hstar.TreeCode
