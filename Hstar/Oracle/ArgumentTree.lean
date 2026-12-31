module

public import Hstar.Bohm.Strictness
public import Hstar.Oracle.ArgumentEnvironment
import Hstar.Oracle.CompletedOrder

/-! # The admissible-pair test controls every finite strict tree -/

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
open Completion (embed embed_le_iff embed_bot_le)
local infixl:80 " •ₐ " => Completion.app
variable {x : Completion}

theorem subtree (i : Fits h) (d : Force h x) (fuel : ℕ) {m : ℕ} (b : Bohm m)
    (kill : Fin m → Bool) (e : b.headKilled fuel kill = true) (ρ : Fin m → Behavior)
    (j : ∀ u, kill u = true → ρ u = I) (ys : List Behavior)
    (a : ∀ q, b.denote (env ρ q) ≤ applyList (h ⋅ q) ys) (p : Behavior) :
    embed (b.denote (env ρ p)) ≤ embed (read ys) •ₐ (embed p •ₐ x) := by
  induction fuel generalizing m b ys with
  | zero => cases e
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot]; exact embed_bot_le _
    | top => cases e
    | join l r =>
      simp only [Bohm.denote_join,sup_le_iff] at a
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
      rw [Bohm.denote_join,Completion.embed_sup]
      exact sup_le (ih l kill u ρ j ys (fun q => (a q).1)) (ih r kill v ρ j ys (fun q => (a q).2))
    | lam b =>
      apply bound
      intro y
      let σ : Fin (m+1) → Behavior := Fin.cases (K ⋅ y) ρ
      let cut : Fin (m+1) → Bool := Fin.cases false kill
      have v (q : Behavior) : env σ q = Fin.cases y (env ρ q) := by
        funext l
        exact Fin.cases (const ..) (fun _ => rfl) l
      rw [Bohm.denote_lam_apply,← v,← snoc]
      apply ih b cut e σ _ (ys ++ [y])
      · intro q
        rw [v,← Bohm.denote_lam_apply,applyList_snoc]
        exact app_mono (a q) le_rfl
      intro l
      exact Fin.cases (by intro g; cases g) (fun u => j u) l
    | kon b =>
      apply bound
      intro y
      rw [Bohm.denote_kon_apply,← snoc]
      apply ih b kill e ρ j (ys ++ [y])
      intro q
      rw [← Bohm.denote_kon_apply _ _ y,applyList_snoc]
      exact app_mono (a q) le_rfl
    | head u ts =>
      have l (q : Behavior) : env ρ q u = q := by rw [env,j u e,identity_apply]
      simp only [Bohm.denote_head_values,l,terms_at] at a ⊢
      exact head_le i d ys _ a p

theorem strict_tree (i : Fits h) (d : Force h x) (fuel : ℕ) (b : Bohm 0)
    (e : b.strictHeads fuel = true) (k : b.denote Fin.elim0 ≤ h) (p : Behavior) :
    embed (b.denote Fin.elim0 ⋅ p) ≤ embed p •ₐ x := by
  induction fuel generalizing b with
  | zero => cases e
  | succ fuel ih =>
    cases b with
    | bot => rw [Bohm.denote_bot,bot_apply]; exact embed_bot_le _
    | top => cases e
    | join l r =>
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
      rw [Bohm.denote_join,sup_le_iff] at k
      rw [Bohm.denote_join,sup_app,Completion.embed_sup]
      exact sup_le (ih l u k.1) (ih r v k.2)
    | lam b =>
      let ρ : Fin 1 → Behavior := fun _ => I
      have u (q : Behavior) : env ρ q = Fin.cases q Fin.elim0 := by
        funext l
        exact Fin.cases (identity_apply _) (fun j => j.elim0) l
      have l (q : Behavior) : b.denote (env ρ q) ≤ applyList (h ⋅ q) [] := by
        rw [u,← Bohm.denote_lam_apply,applyList]
        exact app_mono k le_rfl
      have v := subtree i d fuel b (Fin.cases (motive := fun _ => Bool) true Fin.elim0)
        e ρ (fun _ _ => rfl) [] l p
      rwa [u,← Bohm.denote_lam_apply,read,Completion.identity_apply] at v
    | kon b =>
      rw [Bohm.denote_kon_apply,headKilled_sound fuel b Fin.elim0 e _ (fun j => j.elim0)]
      exact embed_bot_le _
    | head u => exact u.elim0

theorem tree (i : Fits h) (d : Force h x) (b : Bohm 0)
    (k : b.denote Fin.elim0 ≤ h) (p : Behavior) :
    embed (b.denote Fin.elim0 ⋅ p) ≤ embed p •ₐ x := by
  have z : K ⋅ BOT = BOT := by apply ext; intro y; rw [const,bot_apply]
  have l := i BOT
  rw [z] at l
  exact strict_tree i d b.weight b ((strictHeads_iff b).mpr
    (le_bot_iff.mp ((app_mono k le_rfl).trans l))) k p

end Argument
end Hstar.Observation.Behavior
