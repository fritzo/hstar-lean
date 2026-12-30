module

public import Hstar.Oracle.LoopCallback

/-! # Unary and simultaneous binary equation induction before comprehension
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop.Callback
open Sequent Sequent.Guarded Shallow
variable {U : Type} [Frame U]
local notation "Q" => Cell U
local notation "B" => basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "I" => Shallow.Basis.i B
local notation "z" => Shallow.Basis.zeroT B
local notation "s" => Shallow.Basis.inr B
local notation "init" => Sequent.start U
local notation "go" => Sequent.advance U
variable (e : Callback U) {r : Cell U → Cell U → Prop} (c : Logic r)
  (w : Compares r e.tape)
local notation "R" => Callback.tape e
local notation "D" => Cell.eq (Callback.observer e) (Shallow.Basis.ci B)
def view (f : U) := sub (comp f tl) hd
include c e w

/-- A single equation is an admissible invariant. -/
theorem single (f g : U) (base : r (trivialQ U) (Cell.eq (comp f z) (comp g z)))
    (step : r ((D).meet (Cell.eq f g)) (Cell.eq (comp f s) (comp g s))) :
    r D (Cell.eq f g) := by
  let q := ((D).meet (Cell.eq f g)).pull hd
  have i : r D (q.pull init) := by
    unfold q
    rw [Cell.pull_pull,Sequent.start,Basis.plug,(B).hd_push,Cell.meet_pull,Cell.eq_pull f g]
    exact c.pair (c.trans (c.truth _) (e.growth c).seed) (c.trans (c.truth _) base)
  have j : r (((D).pull tl).meet q) (q.pull go) := by
    have n := c.pull (c.pair (c.trans (c.left _ _) (e.growth c).next) step) hd
    rw [Cell.meet_pull ((D).pull _),Cell.eq_pull (comp f s),(B).assoc,(B).assoc,
      Cell.pull_pull] at n
    unfold q
    rw [Cell.pull_pull,Sequent.advance,(B).hd_push,Cell.meet_pull _ _ (comp s hd),
      Cell.eq_pull f g (comp s hd)]
    exact c.trans (c.right _ _) n
  let u := (B).ap (B).k f
  let v := (B).ap (B).k g
  have h : r (((D).pull tl).meet q) (Cell.eq (view u) (view v)) := by
    unfold q view u v
    rw [Cell.meet_pull,Cell.eq_pull f g,(B).constant,(B).constant,e.machine.applyConst,
      e.machine.applyConst]
    exact c.trans (c.right _ _) (c.right _ _)
  have a : r D ((D).pull I) := by rw [pull_id]; exact c.refl _
  have l := e.recover c a (w D q u v i j h)
  unfold u v at l
  rwa [e.machine.applyConst,e.machine.applyConst,(B).right,(B).right] at l

/-- Compare two rows. The step need not use the induction hypothesis. -/
theorem row (p : Q) (f g : U) (base : comp (view f) init = comp (view g) init)
    (tail : r ((p.pull tl).meet ((D).pull hd)) (Cell.eq (comp (view f) go) (comp (view g) go))) :
    r p (Cell.eq (comp R f) (comp R g)) := by
  let q := ((D).pull hd).meet (Cell.eq (view f) (view g))
  apply w p q
  · unfold q
    unfold Sequent.start Basis.plug at base
    rw [Cell.meet_pull,Cell.pull_pull,Sequent.start,Basis.plug,(B).hd_push,Cell.eq_pull (view f),base]
    exact c.pair (c.trans (c.truth _) (e.growth c).seed) (c.identity _ _)
  · have y := c.pull (e.growth c).next hd
    rw [Cell.pull_pull] at y
    have t := c.trans (c.right (p.pull tl) q) (c.left _ _)
    unfold q
    rw [Cell.meet_pull _ _ go,Cell.pull_pull,show comp hd go = comp s hd from (B).fst _ _,
      Cell.eq_pull (view f)]
    exact c.pair (c.trans t y) (c.trans (c.pair (c.left _ _) t) tail)
  exact c.trans (c.right _ _) (c.right _ _)

omit w in
theorem openRow (p : Q) (f g : U) (h : r p (Cell.eq (comp R f) (comp R g))) :
    r ((p.pull tl).meet ((D).pull hd)) (Cell.eq (view f) (view g)) := by
  have d := c.pull h tl
  rw [Cell.eq_pull,(B).assoc,(B).assoc] at d
  exact e.recover c (c.right _ _) (c.trans (c.left _ _) d)

/-- Check a corner, the two axes and the simultaneous successor.
The postprocessor k may be any program. -/
theorem square (f g k : U)
    (corner : comp (view (comp f z)) init = comp (view (comp g z)) init)
    (left : comp (view (comp f z)) go = comp (view (comp g z)) go)
    (right : comp (view (comp f s)) init = comp (view (comp g s)) init)
    (stepF : comp (view (comp f s)) go = comp k (view f))
    (stepG : comp (view (comp g s)) go = comp k (view g)) :
    r (((D).pull tl).meet ((D).pull hd)) (Cell.eq (view f) (view g)) := by
  apply e.openRow c
  apply e.single c w
  · rw [(B).assoc,(B).assoc]
    apply e.row c w _ _ _ corner
    rw [left]
    exact c.identity _ _
  rw [(B).assoc R f s,(B).assoc R g s]
  apply e.row c w _ _ _ right
  rw [stepF,stepG]
  exact c.congruence (e.openRow c _ f g (c.right _ _)) k

end Loop.Callback

end Hstar.Observation.Completion.Reflection
