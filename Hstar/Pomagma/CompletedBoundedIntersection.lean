module

import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.A.CompletedPairs
public import Hstar.Pomagma.Completed

/-! # Bounded iteration for intersection with a finite closure -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Completion

local notation "P" => embed (Algebra.denote Term.intersection)
local notation "I" => embed (Algebra.denote Term.identity)

/-- Start at c x and iterate y ↦ c (y ⊔ f y). -/
def rounds (c f : Completion) : Nat → Completion
  | 0 => c
  | n + 1 => comp (comp c (I ⊔ f)) (rounds c f n)

theorem rounds_succ (c f x : Completion) (n : Nat) :
    app (rounds c f (n + 1)) x =
      app c (app (rounds c f n) x ⊔ app f (app (rounds c f n) x)) := by
  rw [rounds, Completion.comp_apply, Completion.comp_apply, sup_app, Completion.identity_apply]

private theorem in_range (c f x : Completion) (n : Nat) :
    app (rounds c f n) x ∈ Set.range (app c) := by
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ n => exact ⟨_, (rounds_succ c f x n).symm⟩

/-- The height certificate excludes chains with n+1 strict increases. -/
theorem intersection_of_height {c : Completion} (hc : isClosure c) (f : Completion) (n : Nat)
    (height : ∀ y : Nat → Completion, (∀ i, y i ∈ Set.range (app c)) →
      (∀ i ≤ n, y i < y (i + 1)) → False) :
    app (app P c) f = rounds c f n := by
  apply ext_app
  intro x
  rw [intersection_apply]
  let y := fun i => app (rounds c f i) x
  have step (i : Nat) : y i ⊔ app f (y i) ≤ y (i + 1) := by
    unfold y
    rw [rounds_succ]
    exact extensive hc _
  have hm : Monotone y := monotone_nat_of_le_succ fun i => le_sup_left.trans (step i)
  have hx (i : Nat) : x ≤ y i := (extensive hc x).trans (hm (Nat.zero_le i))
  have upper := map_closure_le (c ⊔ f) x
  rw [sup_app, sup_le_iff] at upper
  have bound (i : Nat) : y i ≤ app (app (embed (Algebra.denote Term.closure)) (c ⊔ f)) x := by
    induction i with
    | zero => exact (app_mono le_rfl (le_closure _ _)).trans upper.1
    | succ i ih =>
      unfold y
      rw [rounds_succ]
      exact (app_mono le_rfl (sup_le ih ((app_mono le_rfl ih).trans upper.2))).trans upper.1
  refine le_antisymm ?_ (bound n)
  by_contra h
  apply height y (in_range c f x)
  intro i hi
  refine lt_of_le_not_ge (hm (Nat.le_succ i)) fun he => h ?_
  refine le_trans (closure_le (a := c ⊔ f) (hx i) ?_) (hm hi)
  rw [sup_app]
  obtain ⟨z, hz⟩ := in_range c f x i
  have hy : y i = app c z := hz.symm
  exact sup_le (by rw [hy, idempotent hc]) (le_sup_right.trans ((step i).trans he))

theorem intersection_of_card {c : Completion} (hc : isClosure c) (f : Completion)
    (ys : Finset Completion) (hr : ∀ x, app c x ∈ ys) (n : Nat) (hn : ys.card ≤ n + 1) :
    app (app P c) f = rounds c f n := by
  apply intersection_of_height hc
  intro y hy hlt
  have hcard : ys.card < (Finset.range (n + 2)).card := by rw [Finset.card_range]; omega
  obtain ⟨i, hi, j, hj, hij, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := y) (by
      intro i _
      obtain ⟨x, hx⟩ := hy i
      exact hx ▸ hr x)
  have strict (i j : Nat) (h : i < j) (hj : j < n + 2) : y i < y j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst i
        exact hlt j (by omega)
      exact (ih (by omega) (by omega)).trans (hlt j (by omega))
  rcases hij.lt_or_gt with h | h
  · exact (strict i j h (Finset.mem_range.mp hj)).ne he
  · exact (strict j i h (Finset.mem_range.mp hi)).ne he.symm

/-- Closed SKJ specialization. The bound is supplied at construction time. -/
def intersectionTerm (c f : Term) : Nat → Term
  | 0 => c
  | n + 1 => .app (.app .b (.app (.app .b c) (.join .identity f))) (intersectionTerm c f n)

theorem intersectionTerm_denote (c f : Term) (n : Nat) :
    embed (Algebra.denote (intersectionTerm c f n)) =
      rounds (embed (Algebra.denote c)) (embed (Algebra.denote f)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds, ← ih, ← Completion.j_apply]
    simp only [comp, app_embed]
    rfl

theorem intersectionTerm_correct (c f : Term) (hc : isClosure (embed (Algebra.denote c)))
    (ys : Finset Completion) (hr : ∀ x, app (embed (Algebra.denote c)) x ∈ ys)
    (n : Nat) (hn : ys.card ≤ n + 1) :
    embed (Algebra.denote (intersectionTerm c f n)) =
      app (app P (embed (Algebra.denote c))) (embed (Algebra.denote f)) := by
  rw [intersectionTerm_denote, intersection_of_card hc _ ys hr n hn]

end Hstar.Pomagma.Completed
