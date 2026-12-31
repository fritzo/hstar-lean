module

public import Hstar.KernelRun.Block
public import Hstar.FixedPointApproximation
import Hstar.Pair.JoinObstruction

/-! # An accepting trace is necessary and sufficient for non-bottom output -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

namespace Block

/-- Operational acceptance, with no bound on the length of a run. -/
inductive Accepts (p : Block) : QuotedTree → Prop where
  | stop {x} : step x p = .accept → Accepts p x
  | more {x y} : step x p = .resume y → Accepts p y → Accepts p x

def run (p : Block) : Nat → QuotedTree → Bool
  | 0, _ => false
  | n+1, x =>
    match step x p with
    | .accept => true
    | .reject => false
    | .resume y => run p n y

variable (p : Block) (x : QuotedTree)

theorem accepted : Accepts p x ↔ ∃ n, run p n x = true := by
  constructor
  · intro h
    induction h with
    | stop e => exact ⟨1,by simp [run,e]⟩
    | more e _ ih =>
      obtain ⟨n,i⟩ := ih
      exact ⟨n+1,by simp [run,e,i]⟩
  rintro ⟨n,h⟩
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    split at h
    · exact .stop (by assumption)
    · contradiction
    · exact .more (by assumption) (ih _ h)

theorem approximant (n : Nat) :
    unfold (val p.body) n ◇ quoteTree x =
      if run p n x then val .identity else ⊥ := by
  induction n generalizing x with
  | zero => simp [unfold,run,bot_apply]
  | succ n ih =>
    rw [unfold,tick,run]
    cases step x p with
    | accept => rfl
    | reject => rfl
    | resume y => exact ih y

theorem live : val p.program ◇ quoteTree x ≠ ⊥ ↔ Accepts p x := by
  rw [runs,ne_eq,← le_bot_iff,fixed_app_le_iff_unfold,not_forall,accepted]
  apply exists_congr
  intro n
  rw [approximant]
  cases run p n x <;> simp [identity_ne_bot]

theorem result (h : Accepts p x) : val p.program ◇ quoteTree x = val .identity := by
  induction h with
  | stop e => rw [runs,fixed_unfold,tick,e,Signal.result]
  | more e _ ih => rw [runs,fixed_unfold,tick,e,Signal.result,← runs,ih]

theorem failure (h : ¬ Accepts p x) : val p.program ◇ quoteTree x = ⊥ :=
  not_not.mp ((live p x).not.mpr h)

end Block

end Hstar.KernelRun
