module

public import Hstar.KernelQuote.Patterns
import Hstar.KernelQuote.Reindex
public import Hstar.KernelQuote.Literal
import Hstar.KernelQuote.Separation
import Hstar.KernelQuote.ZeroArgs

/-! # Factor a finite binary test into two positive inputs and two excess masks -/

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

variable {r : Nat} (a : Fin r → Bits n) (b : Fin r → Bits m)

/-- A common index ties the two required subsets together. -/
def both := emit a (fun t => guard (b t) (projection t)) (List.finRange r)

theorem both_le (p : Bits n) (q : Bits m) (z : Behavior) :
    val (both a b) ◇ val (code p) ◇ val (code q) ≤ z ↔
      ∀ t, Included (a t) p → Included (b t) q → val (projection t) ≤ z := by
  suffices h : ∀ ts : List (Fin r),
      val (emit a (fun t => guard (b t) (projection t)) ts) ◇ val (code p) ◇ val (code q) ≤ z ↔
      ∀ t ∈ ts, Included (a t) p → Included (b t) q → val (projection t) ≤ z by
    simpa only [both,List.mem_finRange,true_implies] using h (List.finRange r)
  intro ts
  induction ts with
  | nil => simp [emit,denote_bottom,bot_apply]
  | cons t ts ih =>
    simp only [emit,merge_value,sup_app,sup_le_iff,ih,List.forall_mem_cons]
    apply and_congr_left'
    by_cases k : Included (a t) p
    · have e : val (guard (a t) (guard (b t) (projection t))) ◇ val (code p) =
          val (guard (b t) (projection t)) := by
        unfold guard
        apply gate_on
        simpa [Included] using k
      rw [e,guard_le]
      simp [k]
    have e : val (guard (a t) (guard (b t) (projection t))) ◇ val (code p) = ⊥ := by
      unfold guard
      apply gate_off
      simpa [Included] using k
    rw [e,bot_apply]
    simp [k]

theorem both_value (p : Bits n) (q : Bits m) :
    val (both a b ▹ code p ▹ code q) =
      val (code fun t => fits a p t && fits b q t) := by
  have h (z : Behavior) :
      val (both a b) ◇ val (code p) ◇ val (code q) ≤ z ↔
        val (code fun t => fits a p t && fits b q t) ≤ z := by
    simp only [both_le,code_bound,Bool.and_eq_true,fits_iff,and_imp]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem upper_hit (p : Bits n) (t : Fin r) (h : ¬ Included p (a t)) :
    val (projection t) ≤ val (upper a ▹ code p) := by
  by_contra e
  apply h
  intro k hk
  by_contra d
  have j := (union_le (excess a) p _).mp le_rfl k hk
  exact e ((code_bound _ _).mp j t (by simp [excess,d]))

theorem upper_miss {s : Bundle} (i : basis ⊆ s) (t : Fin r) :
    Proves s (.eq (read (upper a ▹ code (a t)) t) BOT) := by
  let xs := List.ofFn (fun k : Fin r => if k = t then Term.identity else BOT)
  have g := Spine.reduce (Head.basic (head i))
    (feed_reduce (List.ofFn fun k => code (excess a k)) (code (a t)))
  exact .trans (congruent g xs) (dispatch_zero i _ (fun k => code (excess a k)) xs
    (fun k h => read_zero i _ t (by simp [excess,h])))

end Table

end Hstar.KernelQuote
