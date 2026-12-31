module

public import Hstar.Oracle.ChurchSignature

/-! # Writing a constructor tree as a closed expression -/

@[expose] public section
namespace Hstar.DependentSyntax.Church

def skip : Nat → Expr
  | 0 => .newest
  | k+1 => .sub (skip k) .drop

def slot : {n : Nat} → Fin n → Expr
  | 0, i => i.elim0
  | n+1, i => Fin.cases (skip n) (fun j => slot j) i

def code {n : Nat} : Tree n → Expr
  | .symbol i => slot i
  | .app f x => .app (code f) (code x)

def bind (v : Expr) : Nat → Expr
  | 0 => v
  | n+1 => .lam (bind v n)

def quoteTree {n : Nat} (t : Tree n) := Expr.lam (bind (code t) n)

end Hstar.DependentSyntax.Church
