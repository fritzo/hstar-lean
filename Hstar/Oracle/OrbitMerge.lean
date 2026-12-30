module

public import Hstar.Oracle.LoopCallback

/-! # Exact exchange between a guarded equation and callback equality
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop.Callback
open Sequent Sequent.Guarded Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "sub" => Shallow.Basis.sub B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "I" => Shallow.Basis.i B
local notation "init" => Sequent.start U
local notation "go" => Sequent.advance U
local notation "s" => Shallow.Basis.inr B
local notation "unit" => trivialQ U
variable (e : Callback U) {r : Cell U → Cell U → Prop} (c : Logic r)
  (w : Compares r e.tape)
local notation "R" => Callback.tape e
local notation "D" => Cell.eq (Callback.observer e) (Shallow.Basis.ci B)
include c w

theorem exchange (f g : U) :
    r D (Cell.eq f g) ↔ r unit (Cell.eq (ap R f) (ap R g)) := by
  constructor
  · intro i
    let q := (D).pull hd
    have a : r unit (q.pull init) := by
      unfold q
      rw [Cell.pull_pull,Sequent.start,Basis.plug,(B).hd_push]
      exact (e.growth c).seed
    have b : r (((unit).pull tl).meet q) (q.pull go) := by
      unfold q
      rw [Cell.pull_pull,Sequent.advance,(B).hd_push]
      have n := c.pull (e.growth c).next hd
      rw [Cell.pull_pull] at n
      exact c.trans (c.right _ _) n
    have j := c.pull i hd
    rw [Cell.eq_pull f g] at j
    have z := w unit q (ap K f) (ap K g) a b
    rw [(B).constant,(B).constant,e.machine.applyConst,e.machine.applyConst,e.kernel,e.kernel] at z
    have t := Machine.applyTo c (z (c.trans (c.right _ _) j)) I
    rwa [e.machine.applyConst,e.machine.applyConst,(B).right,(B).right] at t
  intro i
  have a := e.extract c f
  have b := e.extract c g
  rw [(B).right] at a b
  exact Machine.chain c (Machine.flipEq c a) (Machine.chain c (c.trans (c.truth _) i) b)

end Loop.Callback

end Hstar.Observation.Completion.Reflection
