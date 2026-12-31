module

import Hstar.KernelQuote.Convergence
import Hstar.KernelQuote.Reindex
public import Hstar.KernelQuote.Extension
public import Hstar.KernelQuote.JoinBasis
import Hstar.KernelQuote.Separation
import Hstar.KernelQuote.ZeroArgs

/-! # A complete comparison with a linear program on the right -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

open Development (spine)

/-- A disjunction of masks, one per active position. -/
def unionMap (v : Fin n → Bits m) : Term :=
  feed (List.ofFn fun k => code (v k))

theorem union_le (v : Fin n → Bits m) (p : Bits n) (z : Behavior) :
    val (unionMap v) ◇ val (code p) ≤ z ↔ ∀ k, p k = true → val (code (v k)) ≤ z := by
  rw [unionMap,feed_apply]
  exact dispatch_le p (fun k => code (v k)) z

theorem signed {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (v : Fin n → Bits m) (p : Bits n) (u : Term) (w : Bits m)
    (h : val u = val (code w)) :
    Proves s (.nle u (unionMap v ▹ code p)) ↔
      ∃ t, w t = true ∧ ∀ k, p k = true → v k t ≠ true := by
  constructor
  · intro d
    by_contra e
    apply d.sound j
    apply (Observation.Completion.embed_le_iff _ _).mpr
    change val u ≤ val (unionMap v) ◇ val (code p)
    rw [h,code_bound]
    intro t ht
    by_contra l
    apply e
    refine ⟨t,ht,fun k hk a => ?_⟩
    exact l ((code_bound (v k) _).mp ((union_le v p _).mp le_rfl k hk) t a)
  rintro ⟨t,ht,b⟩
  let xs := List.ofFn (fun k : Fin m => if k = t then Term.identity else BOT)
  have left : Proves s (.nle (spine u xs) BOT) := by
    rw [Head.exact (head i) j]
    change val (read u t) ≠ ⊥
    rw [read_equal _ h]
    exact (bit w _).mpr ht
  have right : Proves s (.eq (spine (unionMap v ▹ code p) xs) BOT) := by
    have g := Spine.reduce (Head.basic (head i))
      (feed_reduce (List.ofFn fun k => code (v k)) (code p))
    exact .trans (congruent g xs)
      (dispatch_zero i p (fun k => code (v k)) xs (fun k a => read_zero i _ t (b k a)))
  exact Spine.strip (Head.basic (head i)) xs (.nle left (.refl _) (.symm right))

end Table

end Hstar.KernelQuote
