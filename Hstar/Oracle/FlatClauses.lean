module

public import Hstar.Oracle.SeededClauses
public import Hstar.Oracle.LoopStream

/-! # Fourteen clauses on one unary predicate without any equality premises
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat.Raw
open UnaryHorn (Clause Premise)
open Seeded.Clauses (dot sub bin put mark)
open Reflection.Finite (Alphabet)
open Formal (first second)
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local notation "I" => c Term.identity
local infixl:70 " ▹ " => Expr.app

inductive Label where
  | test | trans | pull | left | right | meet | intro | elim | form
  | stable | identity | replace | collect | fixed
  deriving Repr, DecidableEq

def labels : List Label :=
  [.test,.trans,.pull,.left,.right,.meet,.intro,.elim,.form,.stable,.identity,
    .replace,.collect,.fixed]

def atom (x y : E) := dot (c .k) (put x y)
def deny (x : E) := dot (c .k) (dot (c .k) (c Finite.unc ▹ x))
def neg (x : E) := deny (dot x T)
def imp (x y : E) := neg (put x (neg y))
def failure := atom (mark (c .bottom)) (mark (c .top))

def seq (x y : E) : Premise Unit := .fact () (put x y)
def ok (x : E) := seq x x
def conclude (l : List (Premise Unit)) (x y : E) : Clause Unit := ⟨l,(),put x y⟩

def fixed : Clause Unit :=
  let call (x : E) := sub T (dot x H)
  let q := neg (atom (call (v 1)) (call (v 2)))
  let t := deny (put (dot (v 0) H) q)
  let y := c .leastFixedPoint ▹ v 3
  conclude [seq t (dot t (v 3))] (v 0) (atom (dot y (v 1)) (dot y (v 2)))

def collect (d op : Term) : Clause Unit :=
  let x := dot H T
  let m := atom (bin (c op) H x) x
  let t := dot (v 0) (put H (dot T T))
  let b := put (imp m t) (imp t m)
  let g := atom (c d) (c (.app .c .identity))
  let a := deny (neg (imp (dot g H) b))
  conclude [ok (v 0)] (deny a) failure

def replace : Clause Unit :=
  let x := dot H H
  let y := dot T H
  let u := put (atom x y) (dot (v 0) (put y T))
  conclude [ok (v 0)] u (dot (v 0) (put x T))

def counter := put (dot (v 0) T) (dot (v 1) (put H T))

def rule (d op : Term) : Label → Clause Unit
  | .test => conclude [] (atom H T) (atom H T)
  | .trans => conclude [seq (v 0) (v 1),seq (v 1) (v 2)] (v 0) (v 2)
  | .pull => conclude [seq (v 0) (v 1)] (dot (v 0) (v 2)) (dot (v 1) (v 2))
  | .left => conclude [ok (v 0),ok (v 1)] (put (v 0) (v 1)) (v 0)
  | .right => conclude [ok (v 0),ok (v 1)] (put (v 0) (v 1)) (v 1)
  | .meet => conclude [seq (v 0) (v 1),seq (v 0) (v 2)] (v 0) (put (v 1) (v 2))
  | .intro => conclude [seq counter failure] (v 0) (deny (v 1))
  | .elim => conclude [seq (v 0) (deny (v 1))] counter failure
  | .form => conclude [ok (v 0)] (deny (v 0)) (deny (v 0))
  | .stable => conclude [ok (v 0)] (neg (neg (v 0))) (v 0)
  | .identity => conclude [] (deny failure) (atom I I)
  | .replace => replace
  | .collect => collect d op
  | .fixed => fixed

def rules (a : Alphabet) (op : Term) := labels.map (rule (Loop.stream a).observer op)
theorem length (a : Alphabet) (op : Term) : (rules a op).length = 14 := rfl

theorem listed (l : Label) : l ∈ labels := by cases l <;> decide

end Flat.Raw

end Hstar.Observation.Completion.Reflection
