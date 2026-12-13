module

public import Hstar.Oracle.GoalCode
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback
import Hstar.Oracle.FixedPointTest

/-! # Unconditional subgoal rules and the code envelope -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.PartrecCompiler (num encodeTerm encodeTerm_injective)
open Hstar.Plotkin (idB idB_ne_bot)
open Hstar.TestingLogic.Testable (natType natType_isClosure)
open Behavior (box rawBoox)
local notation "ap" => Behavior.app
local notation "TOP" => (Top.top : Behavior)
local notation "BOOX" => embed rawBoox

variable (d : GoalCode)

theorem boxed (x : Completion) :
    app (embed (Algebra.denote .box)) x ≤ d.W ↔ app (embed d.transition) x ≤ d.W := by
  have h : app BOOX (app (embed (Algebra.denote .box)) x) =
      app (embed (Algebra.denote .box)) x := by
    approximate_completion
    exact Behavior.rawBoox_box _
  rw [W, bind_reflect, h, box_eval]

theorem envelope (x : Completion) : app BOOX x ≤ d.W ↔ x ≤ d.W := by
  have h : x ≤ app BOOX x := by
    approximate_completion
    exact Behavior.rawBoox_extensive _
  exact ⟨h.trans, fun hx => (app_mono le_rfl hx).trans_eq (wellFoundedPart_boox _)⟩

theorem tag_clash {t u : Term} (hne : t ≠ u) :
    Reach.valid (ap d.tag (d.code t ⊔ d.code u)) = TOP := by
  let x := d.code t ⊔ d.code u
  have lower (a : Term) (ha : d.code a ≤ x) : num (encodeTerm a) ≤ ap d.tag x :=
    (d.tag_code a).ge.trans (Behavior.app_mono le_rfl ha)
  have err : Reach.valid (ap d.tag x) = TOP := by
    rcases Reach.cases_code (ap d.tag x) with hb | ⟨n, _, hn⟩ | ht
    · have hh := Behavior.app_mono (le_refl TestingLogic.Testable.natTest)
        (Behavior.app_mono (le_refl natType) (lower t le_sup_left))
      change Reach.valid (num _) ≤ Reach.valid _ at hh
      rw [Reach.valid_num, hb] at hh
      exact (idB_ne_bot (le_antisymm hh _root_.bot_le)).elim
    · have eq (a : Term) (ha : d.code a ≤ x) : encodeTerm a = n := by
        have hl := (lower a ha).trans ((natType_isClosure.extensive _).trans_eq hn)
        have hh := Behavior.app_mono (le_refl (ap Reach.lookup (num (encodeTerm a)))) hl
        rw [Reach.lookup_num, Reach.lookup_num, ite_eq_left rfl] at hh
        by_contra h
        rw [ite_eq_right h] at hh
        exact idB_ne_bot (le_antisymm hh _root_.bot_le)
      exact (hne (encodeTerm_injective ((eq t le_sup_left).trans (eq u le_sup_right).symm))).elim
    · exact ht
  exact err

theorem cast_clash {t u : Term} (hne : t ≠ u) :
    ap d.cast (d.code t ⊔ d.code u) = TOP := by
  let x := d.code t ⊔ d.code u
  have err : Reach.valid (ap d.tag x) = TOP := d.tag_clash hne
  have h := Behavior.map_closure_le d.repair x
  change ap d.repair (ap d.cast x) ≤ ap d.cast x at h
  rw [repair_apply, ← show ap d.tag x = ap d.index (ap d.cast x) from Behavior.comp_apply _ _ _,
    err, Behavior.top_apply] at h
  exact le_antisymm _root_.le_top h

/-- Partial inputs and passing aliases both contribute. The latter must
discharge all the obligations of their cast, including the canonical ones. -/
theorem decomposition :
    d.W = enumeration (fun x => Reach.valid (ap d.tag x) = ⊥) ⊔
      enumeration (fun x => Reach.valid (ap d.tag x) = idB ∧
        embed (ap d.eval (ap d.cast x)) ≤ d.W) := by
  have h := wellFoundedPart_eq d.transition
  change d.W = enumeration (fun x => embed (ap d.transition x) ≤ d.W) at h
  apply le_antisymm
  · refine h.le.trans (enumeration_le.mpr fun x hx => ?_)
    rcases d.cases_input x with ⟨hb, _⟩ | ⟨_, hi, _⟩ | ht
    · exact le_sup_of_le_left (le_iSup_of_le x (le_iSup_of_le hb le_rfl))
    · rw [transition_apply, hi, Plotkin.id_app, ← app_embed, envelope] at hx
      exact le_sup_of_le_right (le_iSup_of_le x (le_iSup_of_le ⟨hi, hx⟩ le_rfl))
    · rw [ht] at hx
      exact (d.proper hx).elim
  · refine sup_le (enumeration_le.mpr fun x hx => (d.reflect x).mpr ?_)
      (enumeration_le.mpr fun x hx => (d.reflect x).mpr ?_)
    · rw [transition_apply, hx, Behavior.bot_apply]
      exact embed_bot_le _
    · rw [transition_apply, hx.1, Plotkin.id_app, ← app_embed, envelope]
      exact hx.2

end Hstar.Observation.Completion.GoalCode
