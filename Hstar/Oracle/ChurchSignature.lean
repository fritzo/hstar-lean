module

public import Hstar.Oracle.DependentSyntax

/-! # Finite signatures and their Church representation in the source calculus

A signature assigns a natural number of arguments to each constructor.
It may have repeated arities, lack nullary constructors or be empty.
-/

@[expose] public section
namespace Hstar.DependentSyntax
namespace Church

variable {n : Nat}

abbrev Signature (n : Nat) := Fin n → Nat

/-- The curried type of a single constructor. -/
def arity (a : SortExpr) : Nat → SortExpr
  | 0 => a
  | k+1 => a.arr (arity a k)

/-- Make the carrier explicit at each binder. -/
def body : {n : Nat} → Signature n → SortExpr → SortExpr
  | 0, _, a => a
  | n+1, s, a => .pi (arity a (s 0)) (body (n := n) (fun i => s i.succ) (a.sub .drop))

def typeOf (s : Signature n) := SortExpr.pi codes (body s (.el .newest))

inductive Tree (n : Nat)
  | symbol (i : Fin n)
  | app (f x : Tree n)
  deriving DecidableEq

/-- The index counts how many more arguments are needed to build a value. -/
inductive Fits (s : Signature n) : Nat → Tree n → Prop
  | symbol (i : Fin n) : Fits s (s i) (.symbol i)
  | app {k : Nat} {f x : Tree n} : Fits s (k+1) f → Fits s 0 x → Fits s k (.app f x)

theorem Fits.unique {s : Signature n} {k l : Nat} {t : Tree n}
    (a : Fits s k t) (b : Fits s l t) : k = l := by
  induction a generalizing l with
  | symbol => cases b; rfl
  | app _ _ ih _ => cases b with
    | app i _ => exact Nat.succ.inj (ih i)

end Church
end Hstar.DependentSyntax
