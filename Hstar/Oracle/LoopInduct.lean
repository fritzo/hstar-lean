module

public import Hstar.Oracle.LoopConversion
public import Hstar.Oracle.LoopCallback
import Hstar.Oracle.LoopRead

/-! # Deriving every equational induction from one comparison rule
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
variable {a : Alphabet}

open LocalData (Syntax machine)
open Sequent Sequent.Guarded
local notation "T" => term a
local notation "B" => basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "O" => term a (Base.observer (stream a))
local notation "R" => term a (tape a)
local notation "I" => Shallow.Basis.i (basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (basis (Syntax a))
local notation "sub" => Shallow.Basis.sub (basis (Syntax a))
local notation "Q" => Cell (Syntax a)
variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop} {p : Cell (Syntax a)}
variable (e : Reduction a) (c : Logic r)

local notation "hd" => Shallow.Basis.hd (basis (Syntax a))
local notation "tl" => Shallow.Basis.tl (basis (Syntax a))
local notation "pack" => repack (Syntax a)
local notation "go" => Sequent.advance (Syntax a)
local notation "init" => Sequent.start (Syntax a)
variable (w : Invariant (stream a) a r)

namespace Reduction

include w

theorem compares : Compares r R :=
  fun p q u v => w p q (T a.z) (T a.s) u v

include e c

/-- The invariant may have arbitrary rank. The claim it certifies has rank zero. -/
theorem conclude {q : Q} (f g : Syntax a) (base : r p (q.pull init))
    (step : r ((p.pull tl).meet q) (q.pull go))
    (agrees : r ((p.pull tl).meet q) ((Cell.eq f g).pull pack)) :
    r p (bound D (Cell.eq f g)) :=
  e.callback.conclude c (compares w) f g base step agrees

theorem equation (f g : Syntax a) :
    r (trivialQ (Syntax a)) (inductionQuery D (Cell.eq f g)) :=
  e.callback.equation c (compares w) f g

end Reduction
end Loop

end Hstar.Observation.Completion.Reflection
