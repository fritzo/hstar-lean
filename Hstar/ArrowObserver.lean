module

public import Hstar.TestableNat
public import Hstar.SelectionBound
import Hstar.Pair.JoinObstruction
import Hstar.ArrowDegree

/-!
# A single observer of unbounded degree on functions of Scott naturals

The observer takes a function and a numeral n. It checks the first n
outputs for totality. The point functions each supply just one value.
-/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)

def checkStep (t : Behavior) : Behavior :=
  lam3 (v0 ⋆ cst I ⋆ (cst (lam3 (cst t ⋆ (v1 ⋆ v0) ⋆ (v2 ⋆ v1 ⋆ v0))) ⋆ v2 ⋆ v1))

theorem checkStep_apply (t r f n : Behavior) :
    app (app (app (checkStep t) r) f) n = app (app n I)
      (app (app (lam3 (cst t ⋆ (v1 ⋆ v0) ⋆ (v2 ⋆ v1 ⋆ v0))) r) f) := by
  unfold checkStep
  beta

def checkPrefix (t : Behavior) : Behavior := fixed (checkStep t)

theorem checkPrefix_zero (t f : Behavior) : app (app (checkPrefix t) f) (numeral 0) = I := by
  rw [checkPrefix, fixed_unfold, checkStep_apply, numeral, k_apply]

theorem checkPrefix_succ (t f : Behavior) (n : Nat) :
    app (app (checkPrefix t) f) (numeral (n + 1)) =
      app (app t (app f (numeral n))) (app (app (checkPrefix t) f) (numeral n)) := by
  conv_lhs => rw [checkPrefix, fixed_unfold, checkStep_apply, numeral, inr_apply]
  beta

/-- Supply one argument of a function on Scott numerals. -/
def point (u : Behavior) : Nat → Behavior
  | 0 => lam1 (v0 ⋆ cst u ⋆ cst ⊥)
  | n + 1 => lam1 (v0 ⋆ cst ⊥ ⋆ cst (point u n))

theorem point_apply (u : Behavior) (i j : Nat) :
    app (point u i) (numeral j) = if j = i then u else ⊥ := by
  induction i generalizing j with
  | zero =>
    cases j <;> rw [point, numeral] <;> beta
    · simp
    · rename_i n
      change app (app (inr (numeral n)) u) ⊥ = _
      simp [inr_apply, bot_apply]
  | succ i ih =>
    cases j <;> rw [point, numeral] <;> beta
    · simp
    · rename_i n
      change app (app (inr (numeral n)) ⊥) (point u i) = _
      simp [inr_apply, ih]

theorem point_sup (u : Behavior) (s : Finset Nat) (j : Nat) :
    app (s.sup (point u)) (numeral j) = if j ∈ s then u else ⊥ := by
  rw [Plotkin.finset_sup_app]
  split
  · rename_i h
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup_of_le h ?_)
    · rw [point_apply]
      split <;> simp
    · simp [point_apply]
  · rename_i h
    exact le_bot_iff.mp (Finset.sup_le fun i hi => by
      simp [point_apply, show j ≠ i from fun e => h (e ▸ hi)])

variable {α : Type} (a : Testable α) (x : α) {d : Behavior}

theorem checkPrefix_points (hd : ∀ n, app d (numeral n) = numeral n)
    (hb : app a.cast ⊥ = ⊥) (s : Finset Nat) (n : Nat) :
    app (app (checkPrefix a.test) (app (arrow d a.cast) (s.sup (point (a.encode x))))) (numeral n) =
      if Finset.range n ⊆ s then I else ⊥ := by
  classical
  induction n with
  | zero => simp [checkPrefix_zero]
  | succ n ih =>
    rw [checkPrefix_succ, ih, arrow_apply, hd, point_sup, Finset.range_add_one]
    have hp := (a.total_encode x).2
    unfold Passes at hp
    by_cases h : n ∈ s
    · simp [h, (a.total_encode x).1, hp, Behavior.identity_apply, Finset.insert_subset_iff]
    · simp [h, hb, a.test_bot, bot_apply, Finset.insert_subset_iff]

theorem checkPrefix_unbounded (hd : ∀ n, app d (numeral n) = numeral n)
    (hb : app a.cast ⊥ = ⊥) (x : α) (k : Nat) :
    ¬ JoinDegree k (Algebra.comp (checkPrefix a.test) (arrow d a.cast)) := by
  classical
  intro h
  have he := JoinDegree.pointwise_iff.mp h (numeral (k + 1))
  let s := Finset.range (k + 1)
  have hn : ¬ app (Algebra.comp (evalAt (numeral (k + 1)))
      (Algebra.comp (checkPrefix a.test) (arrow d a.cast))) (s.sup (point (a.encode x))) ≤ ⊥ := by
    rw [Behavior.comp_apply, evalAt_apply, Behavior.comp_apply, checkPrefix_points a x hd hb,
      ite_eq_left (Finset.Subset.refl s), le_bot_iff]
    exact identity_ne_bot
  obtain ⟨t, _, ht, hbad⟩ := he.indexed s (point (a.encode x)) ⊥ hn
  have hm : ¬ Finset.range (k + 1) ⊆ t := by
    intro hs
    have := (Finset.card_le_card hs).trans ht
    simp at this
    omega
  rw [Behavior.comp_apply, evalAt_apply, Behavior.comp_apply, checkPrefix_points a x hd hb,
    ite_eq_right hm] at hbad
  exact hbad le_rfl

theorem natArrow_no_finite (hb : app a.cast ⊥ = ⊥) (x : α) (k : Nat) :
    ¬ FiniteSelection k (arrow natType a.cast) :=
  fun h => checkPrefix_unbounded a natType_numeral hb x k (h.degree _)

end Hstar.TestingLogic.Testable
