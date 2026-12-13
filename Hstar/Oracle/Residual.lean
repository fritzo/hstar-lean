module

import Hstar.Oracle.Transfer
import Hstar.StrictPairCompleteness
public import Hstar.Oracle.InductiveSup
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Semantic

/-! # Additive premises and covariant bounds -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

/-- Binary additivity and preservation of the empty join. -/
structure Additive (f : Completion) : Prop where
  bot : app f BOT = BOT
  join : ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y

theorem additive_embed {f : Behavior} (h : Behavior.app f ⊥ = ⊥)
    (hj : Behavior.PreservesJoin f) : Additive (embed f) := by
  refine ⟨by rw [app_embed, h], fun x y => ?_⟩
  approximate_completion
  exact hj _ _

/-- The preimage of a principal ideal under an additive map is principal. -/
theorem Additive.counit {f : Completion} (hf : Additive f) (x : Completion) :
    app f (ruleStep Set.univ f x) ≤ x := by
  let D := {b : Behavior // app f (embed b) ≤ x}
  have : Nonempty D := ⟨⟨⊥, hf.bot.trans_le (embed_bot_le _)⟩⟩
  have hd : Directed (· ≤ ·) (fun b : D => b.val) := by
    intro a b
    refine ⟨⟨a.val ⊔ b.val, ?_⟩, le_sup_left, le_sup_right⟩
    rw [embed_sup, hf.join]
    exact sup_le a.property b.property
  have h : ruleStep Set.univ f x ≤ ⨆ b : D, embed b.val := by
    apply ruleStep_le.mpr
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    exact le_iSup_of_le (⟨b.val, (app_mono le_rfl b.property).trans hy⟩ : D) le_rfl
  refine (app_mono le_rfl h).trans ?_
  rw [app_directed_embed _ hd]
  exact iSup_le fun b => b.property

theorem Additive.adjunction {f : Completion} (hf : Additive f) :
    GaloisConnection (app f) (ruleStep Set.univ f) := by
  intro y x
  exact ⟨fun h => ruleStep_le.mp le_rfl y (Set.mem_univ _) h,
    fun h => (app_mono le_rfl h).trans (hf.counit x)⟩

def covariantSup (f g : Completion) : Completion :=
  sInf {x | ∀ y, app f y ≤ app g x → y ≤ x}

theorem covariantSup_closed {f g y : Completion}
    (h : app f y ≤ app g (covariantSup f g)) : y ≤ covariantSup f g :=
  le_sInf fun _ hx => hx y (h.trans (app_mono le_rfl (sInf_le hx)))

theorem covariantSup_eq (f g : Completion) :
    covariantSup f g = ruleStep Set.univ f (app g (covariantSup f g)) := by
  have h : ruleStep Set.univ f (app g (covariantSup f g)) ≤ covariantSup f g :=
    ruleStep_le.mpr fun _ _ hy => covariantSup_closed hy
  refine le_antisymm (sInf_le ?_) h
  intro y hy
  exact ruleStep_le.mp le_rfl y (Set.mem_univ _) (hy.trans (app_mono le_rfl h))

theorem Additive.reflect {f : Completion} (hf : Additive f) (g y : Completion) :
    y ≤ covariantSup f g ↔ app f y ≤ app g (covariantSup f g) := by
  rw [hf.adjunction, ← covariantSup_eq]

theorem covariantSup_identity (f : Completion) :
    covariantSup f I = inductiveSup Set.univ f := by
  unfold covariantSup inductiveSup InductiveBound
  simp only [identity_apply, Set.mem_univ, forall_true_left]

theorem Additive.reflect_identity {f : Completion} (hf : Additive f) (y : Completion) :
    y ≤ inductiveSup Set.univ f ↔ app f y ≤ inductiveSup Set.univ f := by
  simpa only [covariantSup_identity, identity_apply] using hf.reflect I y

local notation "TOP" => embed (Top.top : Behavior)

/-- Right adjoints can fail directed continuity in the bound itself. -/
theorem div_residual_discontinuous :
    let r := ruleStep Set.univ (embed Behavior.div)
    ∃ x : ℕ → Completion, Monotone x ∧ (⨆ n, r (x n)) < r (⨆ n, x n) := by
  intro r
  obtain ⟨x, hx, hn, he⟩ := not_compact_top
  refine ⟨fun n => embed (x n), fun _ _ h => (embed_le_iff _ _).mpr (hx h), ?_⟩
  have hb (n : ℕ) : r (embed (x n)) ≤ BOT := by
    apply ruleStep_le.mpr
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    have h := (embed_le_iff _ _).mp ((embed_app_le le_rfl b.property).trans hy)
    by_cases h0 : b.val = ⊥
    · rw [h0]
    · rw [Behavior.div_eq_top_of_ne_bot h0] at h
      exact (hn n (le_antisymm _root_.le_top h)).elim
  have ht : TOP ≤ r TOP := ruleStep_le.mp le_rfl _ (Set.mem_univ _) (le_embed_top _)
  rw [he]
  exact lt_of_le_of_lt (iSup_le hb) (lt_of_lt_of_le
    (lt_of_le_of_ne (embed_bot_le _) (fun h => Behavior.bot_ne_top (embedding.injective h))) ht)

end Hstar.Observation.Completion
