module

public import Hstar.Oracle.LoopClauseSyntax

/-! # Computing every conjunction from its input iterators

A temporary pair of expressions carries an iterator and a body.
Only the keys placed in judgments need the label computed by the
iterator. In particular, comprehension uses a single rank check.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open UnaryHorn (Clause Premise)
open Seeded.Clauses (Label labels put dot sub mark bin eqn domain)
open RankFold.Clauses (index higher conjunction)
open Formal (first second)
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local notation "Z" => c RankFold.start
local infixl:70 " ▹ " => Expr.app

def key (p : E × E) := put (index p.1) p.2
def pull (p : E × E) (x : E) := (p.1,dot p.2 x)
def neg (p : E × E) := (c RankFold.next ▹ p.1,dot (c .k) p.2)
def deny (p : E × E) := (c RankFold.next ▹ p.1,c Finite.unc ▹ p.2)
def meet (p q : E × E) := (higher p.1 q.1,bin (conjunction p.1 q.1) p.2 q.2)
def imp (p q : E × E) := neg (meet p (neg q))

def seq (x y : E) : Premise Unit := .fact () (put x y)
def conclude (h : List (Premise Unit)) (x y : E) : Clause Unit := ⟨h,(),put x y⟩
def failure := Seeded.Clauses.key Seeded.Clauses.absurd

variable (b : Base) (reader w : Term)

def guard (i : ℕ) : Premise Unit :=
  .eq (c b.observer ▹ v i) (c (.app .c .identity) ▹ v i)

def input (i : ℕ) := (c reader ▹ v i,v (i + 1))

def fresh (intro : Bool) : Clause Unit :=
  let p := input reader 0
  let q := input reader 2
  let t := meet (pull p T) (q.1,sub (dot q.2 T) H)
  let y := put (mark (index q.1)) q.2
  let h := [guard b 0,guard b 2]
  if intro then conclude (h ++ [seq (key t) failure]) (key p) y
  else conclude (h ++ [seq (key p) y]) (key t) failure

def replace : Clause Unit :=
  let p := input reader 0
  let x := dot H H
  let y := dot T H
  let t := meet (Z,put x y) (pull p (put y T))
  conclude [guard b 0] (key t) (key (pull p (put x T)))

/-- The same input iterator determines the labels of both implications,
their conjunction and the restriction to data. -/
def rejection (q : E × E) :=
  let x := (Z,c w)
  let y := pull q (put H (dot T T))
  let both := meet (imp x y) (imp y x)
  let u := imp (pull (Z,(domain b.observer).2) H) both
  deny (deny (neg u))

def collect : Clause Unit :=
  conclude [guard b 0] (key (rejection b w (input reader 0))) failure

def loop : Clause Unit :=
  let p := input reader 0
  let q := input reader 2
  let t := meet (pull p T) q
  let init := put (mark (v 4)) (c .identity)
  let step := put (dot (v 5) H) T
  let call (u : E) := sub (dot u T) H
  let scan := c b.scan ▹ v 4 ▹ v 5
  conclude [guard b 0,guard b 2,
    seq (key p) (key (pull q init)),
    seq (key t) (key (pull q step)),
    seq (key t) (Seeded.Clauses.key (eqn (call (v 6)) (call (v 7))))]
    (key p) (Seeded.Clauses.key (eqn (dot scan (v 6)) (dot scan (v 7))))

def rule : Label → Clause Unit
  | .refl => let x := key (input reader 0)
             conclude [guard b 0] x x
  | .left =>
    let p := input reader 0
    conclude [guard b 0,guard b 2] (key (meet p (input reader 2))) (key p)
  | .right =>
    let q := input reader 2
    conclude [guard b 0,guard b 2] (key (meet (input reader 0) q)) (key q)
  | .pair =>
    let p := put (v 0) (v 1)
    let q := input reader 2
    let u := input reader 4
    conclude [guard b 2,guard b 4,seq p (key q),seq p (key u)] p (key (meet q u))
  | .intro => fresh b reader true
  | .elim => fresh b reader false
  | .replace => replace b reader
  | .collect => collect b reader w
  | .close => loop b reader
  | l => Clauses.rule b reader w l

def rules := labels.map (rule b reader w)

theorem length : (rules b reader w).length = 13 := rfl

end Hstar.Observation.Completion.Reflection.Loop.Direct
