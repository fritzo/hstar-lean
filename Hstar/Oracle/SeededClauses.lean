module

public import Hstar.Oracle.SeededClauseSyntax

/-! # The thirteen logical clauses of arithmetic

The rank computation supplies syntax for two premises. The resulting
clauses contain only unary facts and equalities. Pairs of expressions
below abbreviate two pieces of syntax.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Seeded.Clauses
open UnaryHorn (Clause Premise)
open Formal (first second)
open DataTerms (curry)

inductive Label where
  | refl | trans | pull | left | right | pair | intro | elim
  | equation | identity | replace | collect | close
  deriving Repr, DecidableEq

def labels : List Label :=
  [.refl,.trans,.pull,.left,.right,.pair,.intro,.elim,.equation,.identity,.replace,.collect,.close]

local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app
local notation "O" => c Term.identity
local notation "H" => c first
local notation "T" => c second

def dot (x y : E) := c .b ▹ x ▹ y
def sub (x y : E) := c .s ▹ x ▹ y
def bin (f x y : E) := sub (dot f x) y
def put := bin (c .pair)
def mark (x : E) := c .k ▹ x
def arrange (x y f : E) := c curry ▹ bin f (dot x H) (dot y T)

def entry (n : ℕ) := (v n,v (n + 1))
def key (p : E × E) := put p.1 p.2
def neg (p : E × E) := (mark p.1,dot (c .k) p.2)
def deny (p : E × E) := (mark p.1,c Finite.unc ▹ p.2)
def pull (p : E × E) (x : E) := (p.1,dot p.2 x)
def eqn (x y : E) := (O,put x y)
def absurd := eqn (mark (c .bottom)) (mark (c .top))
def test (f : E) := eqn (sub (dot f T) H) (mark (c .bottom))
def domain (observer : Term) := eqn (c observer) (c (.app .c .identity))

/-- `combine n p q` reserves `width` variables starting at `n`.
It supplies positive premises and the two fields of the conjunction. -/
structure Builder (P : Type) where
  proof : P
  check : E → List (Premise P)
  width : ℕ
  combine : ℕ → E × E → E × E → List (Premise P) × (E × E)

variable {P : Type} (d : Builder P)

def seq (x y : E) := Premise.fact d.proof (put x y)
def conclude (xs : List (Premise P)) (x y : E) : Clause P := ⟨xs,d.proof,put x y⟩

def fresh (intro : Bool) : Clause P :=
  let (g,w) := d.combine 4 (pull (entry 0) T) (v 2,sub (dot (v 3) T) H)
  let x := put (key w) (key absurd)
  let y := put (key (entry 0)) (put (mark (v 2)) (v 3))
  if intro then ⟨g ++ [.fact d.proof x],d.proof,y⟩ else ⟨g ++ [.fact d.proof y],d.proof,x⟩

/-- Four conjunctions for comprehension. Each uses a separate set of witnesses. -/
def collect (observer : Term) : Clause P :=
  let x := test H
  let y := pull (entry 0) (put H (dot T T))
  let (g,l) := d.combine 2 x (neg y)
  let (h,r) := d.combine (2 + d.width) y (neg x)
  let (i,w) := d.combine (2 + 2 * d.width) (neg l) (neg r)
  let (j,u) := d.combine (2 + 3 * d.width) (pull (domain observer) H) (neg w)
  let z := deny (neg (neg u))
  conclude d (g ++ h ++ i ++ j) (key (deny z)) (key absurd)

/-- The observer and normalizer enter as closed terms. -/
def close (observer normalizer : Term) : Clause P :=
  let x := bin (arrange O O (c Merge.zero)) (pull (domain observer) H).2 (test (v 2)).2
  let (g,w) := d.combine 5 (pull (entry 0) T) (O,x)
  let f := dot (c normalizer) (v 2)
  let y := eqn (sub (dot (c .closure) (v 4)) f) f
  let e := Premise.eq (P := P) (sub (v 4) f) (dot (c normalizer) (v 3))
  conclude d (g ++ [e,seq d (key w) (key (test (v 3)))]) (key (entry 0)) (key y)

def rule (observer normalizer : Term) : Label → Clause P
  | .refl =>
    let x := key (entry 0)
    conclude d (d.check (v 0)) x x
  | .trans => conclude d [seq d (v 0) (v 1),seq d (v 1) (v 2)] (v 0) (v 2)
  | .pull =>
    conclude d [seq d (key (entry 0)) (key (entry 2))]
      (key (pull (entry 0) (v 4))) (key (pull (entry 2) (v 4)))
  | .left =>
    let (g,w) := d.combine 4 (entry 0) (entry 2)
    conclude d g (key w) (key (entry 0))
  | .right =>
    let (g,w) := d.combine 4 (entry 0) (entry 2)
    conclude d g (key w) (key (entry 2))
  | .pair =>
    let (g,w) := d.combine 6 (entry 2) (entry 4)
    let x := key (entry 0)
    conclude d (g ++ [seq d x (key (entry 2)),seq d x (key (entry 4))]) x (key w)
  | .intro => fresh d true
  | .elim => fresh d false
  | .equation => conclude d [] (key (neg (neg (O,v 0)))) (put O (v 0))
  | .identity => conclude d [] (key (neg absurd)) (key (eqn O O))
  | .replace =>
    let x := dot H H
    let y := dot T H
    let (g,w) := d.combine 2 (eqn x y) (pull (entry 0) (put y T))
    conclude d g (key w) (key (pull (entry 0) (put x T)))
  | .collect => collect d observer
  | .close => close d observer normalizer

def logic (observer normalizer : Term) := labels.map (rule d observer normalizer)

theorem member (o n : Term) (l : Label) : rule d o n l ∈ logic d o n :=
  List.mem_map_of_mem (show l ∈ labels by cases l <;> decide)

end Hstar.Observation.Completion.Reflection.Seeded.Clauses
