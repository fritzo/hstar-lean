module

public import Hstar.Oracle.WellFounded
public import Hstar.Archive.PlotkinRE
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback

/-! # A guarded universal transition on free subgoal programs -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.PartrecCompiler
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat (quote encP encP_quote decP decP_num)
open Hstar.Quoting (EVAL EVAL_quote)
open Hstar.TestingLogic.Testable (natTest natType)
open Behavior (box rawBoox closure)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => embed idB

/-- Only the canonical equations are required of the three pure programs. -/
structure GoalCode where
  pack : Behavior
  index : Behavior
  eval : Behavior
  number : ∀ t, ap index (ap pack (quote t)) = num (encodeTerm t)
  execute : ∀ t, ap eval (ap pack (quote t)) = Algebra.denote t

namespace GoalCode

def scott : GoalCode where
  pack := idB
  index := encP
  eval := EVAL
  number t := by rw [id_app, encP_quote]
  execute t := by rw [id_app, EVAL_quote]

variable (d : GoalCode)

def code (t : Term) := ap d.pack (quote t)

/-- Whenever a tag becomes total, include its entire canonical program. -/
def repair := lam1 ((cst natTest ⋆ (cst natType ⋆ (cst d.index ⋆ v0))) ⋆
  (cst d.pack ⋆ (cst decP ⋆ (cst natType ⋆ (cst d.index ⋆ v0)))))

def cast := closure d.repair

theorem repair_apply (x : Behavior) : ap d.repair x =
    ap (Reach.valid (ap d.index x)) (ap d.pack (ap decP (Reach.code (ap d.index x)))) := by
  unfold repair Reach.valid Reach.code
  beta

theorem cast_code (t : Term) : ap d.cast (d.code t) = d.code t := by
  rw [cast, Behavior.closure_eq_iff, repair_apply, code, number, Reach.valid_num,
    Reach.code_num, id_app, decP_num]

def tag := Algebra.comp d.index d.cast

theorem tag_code (t : Term) : ap d.tag (d.code t) = num (encodeTerm t) := by
  rw [tag, Behavior.comp_apply, cast_code]
  exact d.number _

def transition := lam1 ((cst natTest ⋆ (cst natType ⋆ (cst d.tag ⋆ v0))) ⋆
  (cst rawBoox ⋆ (cst d.eval ⋆ (cst d.cast ⋆ v0))))

theorem transition_apply (x : Behavior) : ap d.transition x =
    ap (Reach.valid (ap d.tag x)) (ap rawBoox (ap d.eval (ap d.cast x))) := by
  unfold transition Reach.valid Reach.code
  beta

theorem transition_code (t : Term) :
    ap d.transition (d.code t) = ap rawBoox (Algebra.denote t) := by
  rw [transition_apply, tag_code, Reach.valid_num, id_app, cast_code, code, execute]

def W := wellFoundedPart d.transition

theorem proper : ¬ embed TOP ≤ d.W := by
  rw [W, wellFoundedPart_eq]
  exact enumeration_proper _

theorem reflect (x : Behavior) :
    embed (box x) ≤ d.W ↔ embed (ap d.transition x) ≤ d.W := by
  rw [W, bind_reflect, app_embed, Behavior.rawBoox_box, app_embed, Behavior.box_apply]

theorem program (t : Term) :
    embed (box (d.code t)) ≤ d.W ↔ embed (Algebra.denote t) ≤ d.W := by
  rw [reflect, transition_code]
  refine ⟨fun h => ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans h, fun h => ?_⟩
  exact (embed_app_le le_rfl h).trans_eq (wellFoundedPart_boox _)

def probe (n : ℕ) := Algebra.comp (ap Reach.lookup (num n)) d.tag

theorem probe_code (t : Term) : ap (d.probe (encodeTerm t)) (d.code t) = idB := by
  rw [probe, Behavior.comp_apply, tag_code, Reach.lookup_num, ite_eq_left rfl]

/-- The guard need only give a lower bound on the payload of a passing alias. -/
theorem cases_input (x : Behavior) :
    (Reach.valid (ap d.tag x) = ⊥ ∧ ap d.transition x = ⊥) ∨
    (∃ t, Reach.valid (ap d.tag x) = idB ∧ Reach.code (ap d.tag x) = num (encodeTerm t) ∧
      d.code t ≤ ap d.cast x ∧ ap rawBoox (Algebra.denote t) ≤ ap d.transition x) ∨
    ap d.transition x = TOP := by
  rw [transition_apply]
  rcases Reach.cases_code (ap d.tag x) with hb | ⟨n, hi, hn⟩ | ht
  · exact .inl ⟨hb, by rw [hb, Behavior.bot_apply]⟩
  · obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    have h := Behavior.map_closure_le d.repair x
    change ap d.repair (ap d.cast x) ≤ ap d.cast x at h
    rw [repair_apply] at h
    rw [← show ap d.tag x = ap d.index (ap d.cast x) from Behavior.comp_apply _ _ _] at h
    rw [hi, hn, decP_num, id_app] at h
    refine .inr (.inl ⟨t, hi, hn, h, ?_⟩)
    rw [hi, id_app, ← d.execute]
    exact Behavior.app_mono le_rfl (Behavior.app_mono le_rfl h)
  · exact .inr (.inr (by rw [ht, Behavior.top_apply]))

theorem probe_bound {x : Behavior} {z : Completion} (hz : ¬ embed TOP ≤ z)
    (hx : embed (ap d.transition x) ≤ z) (t : Term) :
    ap (d.probe (encodeTerm t)) x = ⊥ ∨
      ap (d.probe (encodeTerm t)) x = idB ∧ embed (Algebra.denote t) ≤ z := by
  rw [probe, Behavior.comp_apply, Reach.lookup_apply]
  rcases d.cases_input x with ⟨hb, _⟩ | ⟨u, hi, hn, _, hu⟩ | ht
  · exact .inl (by rw [hb, Behavior.bot_apply])
  · rw [hi, hn, id_app, eq_num]
    split
    next he =>
      obtain rfl := encodeTerm_injective he
      exact .inr ⟨rfl, ((embed_le_iff _ _).mpr
        ((Behavior.rawBoox_extensive _).trans hu)).trans hx⟩
    next => exact .inl rfl
  · rw [ht] at hx
    exact (hz hx).elim

open Classical in
theorem readout (t : Term) :
    app d.W (embed (d.probe (encodeTerm t))) =
      if embed (Algebra.denote t) ≤ d.W then I else BOT := by
  apply le_antisymm
  · conv_lhs => rw [W, wellFoundedPart_eq, enumeration_apply]
    refine iSup_le fun x => iSup_le fun hx => ?_
    rcases d.probe_bound d.proper hx t with hb | ⟨hi, ht⟩
    · rw [hb]; exact embed_bot_le _
    · rw [hi, ite_eq_left ht]
  · split
    next h =>
      have hh := app_mono ((d.program t).mpr h) (le_refl (embed (d.probe (encodeTerm t))))
      rwa [app_embed, Behavior.box_apply, probe_code] at hh
    next => exact embed_bot_le _

end GoalCode
end Hstar.Observation.Completion
