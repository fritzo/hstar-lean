module

public import Hstar.Oracle.ArgumentDelay
import Hstar.ArityJoin
import Hstar.CombinatorEquations

/-! # Recovering callback arity and bounding its trailing arguments -/

@[expose] public noncomputable section
namespace Hstar.Observation.Behavior
namespace Argument
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "K" => raise
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => Algebra.comp
variable {f g h k p : Behavior} {m n : ℕ}

def feed (ts : List Behavior) (p : Behavior) := ts.map fun t => t ⋅ p

theorem size (ts : List Behavior) (p : Behavior) : (feed ts p).length = ts.length := by
  simp only [feed,List.length_map]

def applyEach : Behavior → List Behavior → Behavior
  | a, [] => a
  | a, b :: bs => applyEach (S ⋅ a ⋅ b) bs

theorem each (a : Behavior) (ts : List Behavior) (p : Behavior) :
    applyEach a ts ⋅ p = applyList (a ⋅ p) (feed ts p) := by
  induction ts generalizing a with
  | nil => rfl
  | cons x xs ih => rw [applyEach,ih,subs_apply]; rfl

theorem const (p z : Behavior) : K ⋅ p ⋅ z = p := k_apply _ _

theorem no_change (ys ts : List Behavior)
    (h : ∀ y, applyList (K ⋅ y) (feed ts (K ⋅ y)) ≤ applyList y ys) :
    ts.length = ys.length + 1 := by
  let n := ts.length + ys.length
  have l : n+1-ts.length = n-ys.length := by
    apply constant_spine_arity_eq
    intro y
    have i := h (delay n y)
    rw [← delay_step,delay,delay,
      raise_iterate_applyList_partial _ _ _ (by rw [size]; unfold n; omega),size,
      raise_iterate_applyList_partial _ _ _ (by unfold n; omega)] at i
    exact i
  unfold n at l
  omega

theorem tail_bound (ys ts : List Behavior) (l : ts.length = ys.length)
    (h : ∀ y, applyList y (feed ts (K ⋅ y)) ≤ applyList y ys)
    (y p : Behavior) : applyList y (feed ts p) ≤ applyList y ys := by
  have a (w : Behavior) : applyEach (K ⋅ y) ts ⋅ w = applyList y (feed ts w) := by
    rw [each,const]
  rw [← a]
  apply (Completion.embed_le_iff ..).mp
  apply probe_all ys.length
  intro k
  let z := blanket ys.length k ⊔ postpone ys.length (k+1) y
  let us := feed ts (K ⋅ z)
  have u : us.length = ys.length := (size ..).trans l
  let bs : List Behavior := List.replicate (k+1) BOT
  have t : applyList (postpone ys.length (k+1) y) us ≤ applyList z us :=
    applyList_mono le_sup_right _
  have e := applyList_mono (t.trans (h z)) bs
  have j (ws : List Behavior) (i : ws.length = ys.length) :
      applyList (applyList (postpone ys.length (k+1) y) ws) bs = applyList y ws := by
    rw [← i,postponed,delayed _ _ _ (List.length_replicate ..)]
  rw [j us u,show z = _ ⊔ _ from rfl,applyList_sup,applyList_sup,
    ← applyList_append,masks,j ys rfl,sup_eq_right.mpr _root_.bot_le] at e
  have v : probe ys.length k ≤ K ⋅ z := app_mono le_rfl le_sup_left
  exact (Completion.embed_le_iff ..).mpr ((app_mono le_rfl v).trans ((a _).le.trans e))

end Argument
end Hstar.Observation.Behavior
