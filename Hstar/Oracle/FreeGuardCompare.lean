module

public import Hstar.Oracle.DiagonalGrid

/-! # Comparing two callbacks on the observed points with a parameter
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

theorem on_points (p : Cell U) (u v : U)
    (i : r ((p.pull tl).meet ((D).pull hd)) (Cell.eq (view u) (view v))) :
    r p (Cell.eq (comp R u) (comp R v)) := by
  let q := (D).pull hd
  have a : r p (q.pull init) := by
    unfold q
    rw [Cell.pull_pull,Sequent.start,Basis.plug,(B).hd_push]
    exact c.trans (c.truth _) (e.growth c).seed
  have b : r ((p.pull tl).meet q) (q.pull go) := by
    unfold q
    rw [Cell.pull_pull,Sequent.advance,(B).hd_push]
    have n := c.pull (e.growth c).next hd
    rw [Cell.pull_pull] at n
    exact c.trans (c.right _ _) n
  exact w p q u v a b i

end Loop.Callback

end Hstar.Observation.Completion.Reflection
