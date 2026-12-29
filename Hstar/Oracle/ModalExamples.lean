module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.ModalOrder
import Hstar.Oracle.ModalTermination

/-! # Lexicographic induction and limits of unnormalized comparison

The first coordinate may decrease while the second resets arbitrarily.
Represent both coordinate relations separately and use commutation.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem exists_box (R : ℕ → ℕ → Prop) : ∃ f, Box f R := by
  let F : Set ℕ →o Set ℕ :=
    ⟨fun X => {i | ∀ j, R i j → j ∈ X}, fun _ _ h _ hi j e => h (hi j e)⟩
  have row (i) : Row (fun X => i ∈ F X) :=
    .inr ⟨{j | R i j}, fun _ => ⟨fun h _ e => h _ e, fun h _ e => h e⟩⟩
  obtain ⟨f,hf⟩ := (operator_iff F).mpr row
  exact ⟨f, fun X i => by rw [hf]; rfl⟩

theorem Box.total_of_rank {f : Completion} {R : ℕ → ℕ → Prop} (h : Box f R)
    (rank : ℕ → ℕ) (lt : ∀ i j, R i j → rank j < rank i) : Total f := by
  apply Set.eq_univ_of_forall
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    apply (operator f).map_lfp.le
    exact (h _ _).mpr fun j e => ih j (lt i j e)

/-- Natural numbers index pairs by the standard pairing bijection. -/
def reset (i j : ℕ) := j.unpair.1 < i.unpair.1
def decrement (i j : ℕ) := j.unpair.1 = i.unpair.1 ∧ j.unpair.2 < i.unpair.2

theorem lexicographic {f g : Completion} (hf : Box f reset) (hg : Box g decrement) :
    Total (f ⊔ g) := by
  have a := hf.total_of_rank (fun i => i.unpair.1) (fun _ _ => id)
  have b := hg.total_of_rank (fun i => i.unpair.2) (fun _ _ h => h.2)
  apply a.commute b
  apply ((hg.mul hf).order (hf.mul hg)).mpr
  rintro i j ⟨k,⟨e,_⟩,lt⟩
  refine ⟨Nat.pair j.unpair.1 (j.unpair.2 + 1), ?_⟩
  simp only [reset, decrement, Nat.unpair_pair, Nat.lt_succ_self, and_true]
  exact lt.trans_eq e

theorem lexicographic_exists :
    ∃ f g, Box f reset ∧ Box g decrement ∧ Total (f ⊔ g) := by
  obtain ⟨f,hf⟩ := exists_box reset
  obtain ⟨g,hg⟩ := exists_box decrement
  exact ⟨f,g,hf,hg,lexicographic hf hg⟩

/-- The same empty output set need not give the same raw behavior. -/
theorem normalization_needed :
    step (app K TOP) ≤ step (app K (app K I)) ∧ ¬ app K TOP ≤ app K (app K I) := by
  constructor
  · rw [step_order]
    intro X i h
    change app (app (app K (app K I)) (reprSet X)) (embed (PartrecCompiler.num i)) = BOT at h
    rw [k_apply, k_apply] at h
    exact False.elim (Plotkin.idB_ne_bot (embedding.injective h))
  intro le
  have h := app_mono (app_mono (app_mono le (le_refl BOT)) (le_refl BOT)) (le_refl BOT)
  rw [k_apply, k_apply, k_apply, top_apply, top_apply, identity_apply] at h
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) h))

end Hstar.Observation.Completion.Kernel
