module

import Hstar.FlatCode
public import Hstar.A.Applications
import Hstar.A.Basis

/-! # Stopping recursive A on a finite observation -/

@[expose] public section

namespace Hstar.AStopping

open Observation (Behavior)
open Observation.Behavior ASimpleIdentity

/-- The increasing bottom approximations to the identity-seeded A. -/
def stage : Nat → Behavior := unfold operator

theorem stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact _root_.bot_le
  | succ n ih => exact app_mono (le_refl operator) ih

theorem stage_le (i : Nat) : stage i ≤ aConstructor :=
  (unfold_le_fixed operator i).trans_eq aConstructor_eq_fixed.symm

/-- A clock can skip a transient prefix and take several unfoldings per tick. -/
structure Clock where
  start : Nat
  stride : Nat
  positive : 0 < stride

def Clock.depth (c : Clock) (i : Nat) := c.start + i * c.stride

def Clock.atTick (c : Clock) (i : Nat) := stage (c.depth i)

theorem Clock.mono (c : Clock) : Monotone c.atTick :=
  fun _ _ h => stage_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

/-- A stopping certificate uses a bounded decreasing count of remaining
tests. An unchanged count must persist for one more tick and determine
equality of the observed outputs. Neither obligation mentions the limit. -/
theorem stop (g : Behavior) (c : Clock) (n : Nat) (remaining : Nat → Nat)
    (initial : remaining 0 ≤ n) (decr : Antitone remaining)
    (step : ∀ i, remaining i = remaining (i + 1) → remaining (i + 1) = remaining (i + 2))
    (readout : ∀ i, remaining i = remaining (i + 1) →
      app g (c.atTick i) = app g (c.atTick (i + 1))) :
    app g (c.atTick n) = app g aConstructor := by
  have persist (i j : Nat) (h : i ≤ j) (he : remaining i = remaining (i + 1)) :
      remaining j = remaining (j + 1) := by
    induction j, h using Nat.le_induction with
    | base => exact he
    | succ j _ ih => exact step j ih
  have stable : remaining n = remaining (n + 1) := by
    by_contra hn
    have dec (i : Nat) (hi : i ≤ n) : remaining (i + 1) < remaining i :=
      lt_of_le_of_ne (decr (Nat.le_succ i)) fun he => hn (persist i n hi he.symm)
    have bound (i : Nat) (hi : i ≤ n + 1) : remaining i + i ≤ n := by
      induction i with
      | zero => exact initial
      | succ i ih =>
        have := dec i (by omega)
        specialize ih (by omega)
        omega
    have := bound (n + 1) le_rfl
    omega
  have tail (j : Nat) (hj : n ≤ j) : app g (c.atTick j) = app g (c.atTick n) := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (readout j (persist _ _ h stable)).symm.trans ih
  refine le_antisymm (app_mono le_rfl (stage_le _)) ?_
  rw [aConstructor_eq_fixed, PlotkinFlat.app_fixed_le_iff]
  intro i
  have hi : i ≤ c.depth (n + i) := by
    unfold Clock.depth
    have := Nat.mul_le_mul_left (n + i) c.positive
    omega
  exact (app_mono le_rfl (stage_mono hi)).trans_eq (tail (n + i) (by omega))

/-- Every output context can supply its own certificate. -/
def Exact (g : Behavior) (depth : Nat) : Prop := app g (stage depth) = app g aConstructor

theorem Exact.later {g : Behavior} {i j : Nat} (h : Exact g i) (hij : i ≤ j) : Exact g j :=
  le_antisymm (app_mono le_rfl (stage_le _)) (h.ge.trans (app_mono le_rfl (stage_mono hij)))

theorem Exact.comp {g : Behavior} {i : Nat} (h : Exact g i) (f : Behavior) :
    Exact (Algebra.comp f g) i := by
  unfold Exact
  rw [Behavior.comp_apply, Behavior.comp_apply, show app g (stage i) = _ from h]

end Hstar.AStopping
