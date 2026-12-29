module

public import Hstar.Oracle.ChurchPower
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.Callback

/-! # Initial segments by precomposition with reflexive closure -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Church
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "J" => embed (Algebra.denote Term.j)
local notation "V" => embed (Algebra.denote Term.closure)

def down (c : Completion) := comp c (app J I)

theorem down_at (c f : Completion) : app (down c) f = app c (I ⊔ f) := by
  rw [down, comp_apply, j_apply]

theorem down_le {c d : Completion} (h : c ≤ d) : down c ≤ down d := comp_mono h le_rfl

theorem le_down (c : Completion) : c ≤ down c := by
  apply le_of_app_le
  intro f
  rw [down_at]
  exact app_mono le_rfl le_sup_right

theorem down_idem (c : Completion) : down (down c) = down c := by
  apply ext_app
  intro f
  rw [down_at, down_at, down_at, ← sup_assoc, sup_idem]

theorem down_V : down V = V := by
  refine le_antisymm ?_ (le_down V)
  apply le_of_app_le
  intro f
  rw [down_at]
  apply le_of_app_le
  intro x
  apply closure_le (le_closure _ _)
  rw [sup_app, identity_apply]
  exact sup_le le_rfl (map_closure_le _ _)

theorem down_zero (f x : Completion) : app (app (down (atom 0)) f) x = x := by
  rw [down_at]
  change app (app (embed (Behavior.app _ _)) _) _ = _
  rw [← app_embed, k_apply, identity_apply]

theorem down_step (n : ℕ) (f x : Completion) :
    app (app (down (atom (n + 1))) f) x =
      app (app (down (atom n)) f) x ⊔ app f (app (app (down (atom n)) f) x) := by
  have step (u v : Completion) :
      app (app (atom (n + 1)) u) v = app u (app (app (atom n) u) v) := by
    unfold atom
    approximate_completion
    exact SystemF.Certificate.run_succ n _ _
  rw [down_at, down_at, step, sup_app, identity_apply]

theorem down_mono : Monotone (fun n => down (atom n)) := by
  apply monotone_nat_of_le_succ
  intro n
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  rw [down_step]
  exact le_sup_left

private theorem strip (x : Completion) :
    app (app (app R x) BOT) I = x := by
  approximate_completion
  exact (Behavior.inr_apply _ _ _).trans (Behavior.identity_apply _)

theorem probe_above {n m : ℕ} (h : n < m) : probe m (down (atom n)) = BOT := by
  unfold probe
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ k => rw [down_zero, path, k_apply, path_bot]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ k =>
      rw [down_step, path, sup_app, sup_app, strip]
      have he : app (app (app (app (down (atom n)) R) K) BOT) I ≤
          app (app (down (atom n)) R) K := by
        clear h ih
        induction n with
        | zero => rw [down_zero, k_apply]; exact embed_bot_le _
        | succ n hh =>
          rw [down_step, sup_app, sup_app, strip]
          exact (sup_le hh le_rfl).trans le_sup_left
      rw [sup_eq_right.mpr he]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem down_member (m n : ℕ) : atom m ≤ down (atom n) ↔ m ≤ n := by
  refine ⟨fun h => ?_,fun e => (le_down _).trans (down_mono e)⟩
  by_contra! e
  have he := path_mono m (app_mono (app_mono h (le_refl R)) (le_refl K))
  change probe m (atom m) ≤ probe m (down (atom n)) at he
  rw [probe_atom, ite_eq_left rfl, probe_above e] at he
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) he))

theorem down_order (m n : ℕ) : down (atom m) ≤ down (atom n) ↔ m ≤ n :=
  ⟨fun h => (down_member m n).mp ((le_down _).trans h),fun h => down_mono h⟩

theorem down_name (m : ℕ) (s : Set ℕ) :
    atom m ≤ down (name s) ↔ ∃ n ∈ s, m ≤ n := by
  constructor
  · intro h
    by_contra he
    have e := path_mono m (app_mono (app_mono h (le_refl R)) (le_refl K))
    change probe m (atom m) ≤ probe m (down (name s)) at e
    rw [probe_atom, ite_eq_left rfl] at e
    have hb : probe m (down (name s)) ≤ BOT := by
      rw [probe, down_at, name, iSup_app_left, iSup_app_left, path_sup]
      refine iSup_le fun n => ?_
      rw [← down_at]
      exact (probe_above (show n.val < m from lt_of_not_ge fun h => he ⟨_,n.property,h⟩)).le
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) (e.trans hb)))
  rintro ⟨n,hn,h⟩
  exact ((down_member m n).mpr h).trans (down_le ((member n s).mpr hn))

open ClosedLambda
local notation "F" => app K I

/-- The step can branch on two independent observations of the same input. -/
def forkStep : Behavior := lam1 (v0 ⋆ (cst (Algebra.denote .j) ⋆
    (v0 ⋆ cst ⊥ ⋆ cst Top.top) ⋆ (cst (Algebra.denote .k) ⋆ cst (Algebra.denote .identity))) ⋆ cst ⊥)

theorem fork_at (x : Completion) :
    app (embed forkStep) x = app (app x (app (app x BOT) TOP ⊔ F)) BOT := by
  rw [← j_apply]
  approximate_completion
  unfold forkStep
  beta

theorem triple_strict :
    atom 0 ⊔ atom 1 ⊔ atom 2 < down (atom 2) := by
  refine lt_of_le_not_ge (sup_le (sup_le ((down_member _ _).mpr (by decide))
    ((down_member _ _).mpr (by decide))) ((down_member _ _).mpr le_rfl)) ?_
  intro h
  let f := embed forkStep
  have hf : app f K = F := by
    unfold f
    rw [fork_at, k_apply, k_apply, sup_eq_right.mpr (embed_bot_le _)]
  have hg : app f F = BOT := by
    unfold f
    rw [fork_at, k_apply, identity_apply]
  have hj : app f (K ⊔ F) = TOP := by
    unfold f
    rw [fork_at, sup_app, sup_app, k_apply, k_apply, identity_apply,
      sup_app, sup_app, k_apply, k_apply, identity_apply, sup_eq_right.mpr (embed_bot_le _),
      sup_eq_left.mpr (le_embed_top _), sup_eq_left.mpr (le_embed_top _)]
  have hl : app (app (down (atom 2)) f) K = TOP := by
    rw [down_step, down_step, down_zero, hf, hj, sup_eq_right.mpr (le_embed_top _)]
  have hr : app (app (atom 0 ⊔ atom 1 ⊔ atom 2) f) K = K ⊔ F := by
    have e (n : ℕ) : app (app (atom (n + 1)) f) K = app f (app (app (atom n) f) K) := by
      unfold atom f
      simp only [app_embed]
      exact congrArg embed (SystemF.Certificate.run_succ n _ _)
    have ez : app (app (atom 0) f) K = K := by
      change app (app (embed (Behavior.app _ _)) _) _ = _
      rw [← app_embed, k_apply, identity_apply]
    rw [sup_app, sup_app, sup_app, sup_app, e 1, e 0, ez, hf, hg,
      sup_eq_left.mpr (embed_bot_le _)]
  have hk := app_mono (app_mono h (le_refl f)) (le_refl K)
  rw [hl, hr] at hk
  have he := app_mono (app_mono hk (le_refl BOT)) (le_refl BOT)
  rw [top_apply, top_apply, sup_app, sup_app, k_apply, k_apply, identity_apply, sup_idem] at he
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) he))


end Hstar.Observation.Completion.Church
