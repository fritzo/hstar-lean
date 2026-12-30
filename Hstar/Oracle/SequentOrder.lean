module

public import Hstar.Oracle.SequentEquality

/-! # Transport of program order by the equality rules

Only the binary operation's compatibility with pullback is needed
to put a comparison into a context.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent.Logic
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "comp" => (Basis.dot B)
local notation "Q" => Cell U
variable {r : Cell U → Cell U → Prop} (c : Logic r)
variable {j : U → U → U} {p : Cell U} {x y z : U}

def Pointwise (j : U → U → U) := ∀ x y t, comp (j x y) t = j (comp x t) (comp y t)

include c

theorem reverse (h : r p (Cell.eq x y)) : r p (Cell.eq y x) := by
  let q := Cell.eq (comp y tl) hd
  have e (u : U) : q.pull ((B).plug u) = Cell.eq y u := by
    change (Cell.eq _ _).pull ((B).push u I) = _
    rw [Cell.eq_pull,(B).assoc,(B).tl_push,(B).right,(B).hd_push]
  rw [← e]
  apply c.replaceIn h
  rw [e]
  exact c.identity _ _

theorem down (d : Pointwise j) (b : j z x = x) (h : r p (Cell.eq x y)) :
    r p (Cell.eq (j z y) y) := by
  let q := Cell.eq (j (comp z tl) hd) hd
  have e (u : U) : q.pull ((B).plug u) = Cell.eq (j z u) u := by
    change (Cell.eq _ _).pull ((B).push u I) = _
    rw [Cell.eq_pull,d,(B).assoc,(B).tl_push,(B).right,(B).hd_push]
  rw [← e]
  apply c.replaceIn (c.reverse h)
  rw [e,b]
  exact c.identity _ _

theorem attach (d : Pointwise j) (h : r p (Cell.eq x y)) (t : U) :
    r p (Cell.eq (j x t) (j y t)) := by
  let q := Cell.eq (j hd (comp t tl)) (comp (j y t) tl)
  have e (u : U) : q.pull ((B).plug u) = Cell.eq (j u t) (j y t) := by
    change (Cell.eq _ _).pull ((B).push u I) = _
    rw [Cell.eq_pull,d,(B).assoc,(B).tl_push,(B).right,(B).hd_push,
      (B).assoc,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn h
  rw [e]
  exact c.identity _ _

theorem up (d : Pointwise j) (assoc : ∀ u v w, j (j u v) w = j u (j v w))
    (b : j x y = y) (h : r p (Cell.eq (j z x) x)) : r p (Cell.eq (j z y) y) := by
  have e := c.attach d h y
  rwa [assoc,b] at e

theorem zero (d : Pointwise j) (f : U) (bot : U) (strict : comp f bot = bot)
    (least : j z bot = z) (b : j z (comp f x) = comp f x) :
    r (Cell.eq x bot) (Cell.eq z bot) := by
  have e := c.down d b (c.congruence (c.refl (Cell.eq x bot)) f)
  rwa [strict,least] at e

end Hstar.Observation.Completion.Reflection.Sequent.Logic
