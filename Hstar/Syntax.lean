module

/-!
# Finite closed SKJ syntax

Only S, K, J, and application are primitive. In particular, neither the target
combinator A nor infinitary joins are constructors of `Term`.
-/

@[expose] public section

namespace Hstar

/-- Finite closed terms of the λ-join-calculus in combinatory form. -/
inductive Term where
  | s : Term
  | k : Term
  | j : Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

namespace Term

/-- The identity combinator, expressed in the SK basis. -/
def identity : Term := app (app s k) k

/-- Binary join, expressed by applying J to its two arguments. -/
def join (x y : Term) : Term := app (app j x) y

end Term
end Hstar
