module

public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.MembershipSyntax

/-! # Spell a class theory with callback membership

The parameter has three components. They are a table of members,
a recognizer of data and a point of the domain. No natural number
operations or pair codes occur in the resulting program.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Formal Flat.Spell
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app
variable {n : Nat}

def applyAt (x y : Term) := Term.s ▹ x ▹ y
def evalAt (x : Term) := (Term.c ▹ .identity) ◆ x
def seed (z : Term) := second ◆ second ◆ z
def domain (z x : Term) := atom (applyAt (first ◆ second ◆ z) x) (evalAt x)
def row (z y : Term) := applyAt (Term.b ◆ evalAt y) (first ◆ z)
def member (z x y : Term) :=
  atom (applyAt (Term.j ◆ evalAt x) (row z y)) (row z y)
def next (v : Fin n → Term) : Fin (n + 1) → Term := Fin.cases first (fun i => v i ◆ second)
def every (p : Term) := deny (neg p)
def fresh (z : Term) := domain (z ◆ second) first

def write {n : Nat} (z : Term) (v : Fin n → Term) : Formula n → Term
  | .eq i j => atom (v i) (v j)
  | .mem i j => member z (v i) (v j)
  | .neg p => neg (write z v p)
  | .and p q => push (write z v p) (write z v q)
  | .or p q => neg (push (neg (write z v p)) (neg (write z v q)))
  | .imp p q => imp (write z v p) (write z v q)
  | .iff p q => push (imp (write z v p) (write z v q)) (imp (write z v q) (write z v p))
  | .all p => every (imp (fresh z) (write (z ◆ second) (next v) p))
  | .ex p => neg (every (imp (fresh z) (neg (write (z ◆ second) (next v) p))))

def state (z : Term) (p : Sentence) := write z Fin.elim0 p
def model (z : Term) : List Sentence → Term
  | [] => domain z (seed z)
  | p :: t => push (state z p) (model z t)

def existsModel (t : List Sentence) := neg (every (neg (model first t)))

end Hstar.Observation.Completion.Reflection.Direct
