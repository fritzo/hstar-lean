module

public import Hstar.Oracle.InductionAlgebra
import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Why the stream representation matters

Total induction is downward closed even after precomposition. Equation
exclusion on arbitrary programs changes truth in both directions along
a three-element chain of constant programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Reflection Shallow.Basis
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)

private theorem constant_pair (a b : Completion) :
    NoRoot (app K (pair a b)) ↔ a ≠ b := by
  simp only [NoRoot, k_apply, hd_pair, tl_pair, forall_const]

theorem no_uniform_induction :
    (¬ ∃ f, ∀ x, NoRoot x ↔ Total (app f x)) ∧
    (¬ ∃ f, ∀ x, (¬ NoRoot x) ↔ Total (app f x)) := by
  have mid : NoRoot (app K (pair BOT TOP)) :=
    (constant_pair _ _).mpr fun h => Behavior.bot_ne_top (embedding.injective h)
  have eq (a : Completion) : ¬ NoRoot (app K (pair a a)) :=
    fun h => (constant_pair _ _).mp h rfl
  have chain (a b c d : Completion) (h : a ≤ b) (k : c ≤ d) :
      app K (pair a c) ≤ app K (pair b d) :=
    app_mono le_rfl ((Shallow.pair_le_iff _ _ _ _).mpr ⟨h,k⟩)
  constructor
  · rintro ⟨f,h⟩
    exact eq BOT ((h _).mpr (((h _).mp mid).down
      (app_mono le_rfl (chain _ _ _ _ le_rfl (embed_bot_le _)))))
  rintro ⟨f,h⟩
  exact (h _).mpr (((h _).mp (eq TOP)).down
    (app_mono le_rfl (chain _ _ _ _ (embed_bot_le _) le_rfl))) mid

end Hstar.Observation.Completion.Kernel
