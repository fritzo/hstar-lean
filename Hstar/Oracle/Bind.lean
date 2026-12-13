module

public import Hstar.Oracle.Residual
public import Hstar.Boox
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Coupled
import Hstar.Polynomial.Inhabitants

/-! # Induction by binding a BOOX to a transition -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda
open Behavior (rawBoox booxArity box)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- The transition returns an enumeration of premises. -/
def bind (r : Behavior) : Behavior := lam1 (cst rawBoox ⋆ v0 ⋆ cst r)

theorem bind_apply (r b : Behavior) : ap (bind r) b = ap (ap rawBoox b) r := by
  unfold bind
  beta

theorem bind_box (r b : Behavior) : ap (bind r) (box b) = ap r b := by
  rw [bind_apply, Behavior.rawBoox_box, Behavior.box_apply]

theorem bind_additive (r : Behavior) : Additive (embed (bind r)) := by
  apply additive_embed
  · rw [bind_apply, Behavior.rawBoox_bot, Behavior.bot_apply]
  · intro x y
    rw [bind_apply, Behavior.rawBoox_preservesJoin, Behavior.sup_app, bind_apply, bind_apply]

def enumeration (p : Behavior → Prop) := ⨆ b, ⨆ (_ : p b), embed (box b)

theorem enumeration_le {p : Behavior → Prop} {x : Completion} :
    enumeration p ≤ x ↔ ∀ b, p b → embed (box b) ≤ x := by
  simp only [enumeration, iSup_le_iff]

theorem enumeration_apply (p : Behavior → Prop) (h : Behavior) :
    app (enumeration p) (embed h) = ⨆ b, ⨆ (_ : p b), embed (ap h b) := by
  simp only [enumeration, iSup_app_embed, app_embed, Behavior.box_apply]

theorem enumeration_proper (p : Behavior → Prop) : ¬ TOP ≤ enumeration p := by
  intro ht
  have hh := app_mono ht (le_refl BOT)
  rw [top_apply, enumeration_apply] at hh
  have hb := hh.trans (iSup_le fun b => iSup_le fun _ =>
    (congrArg embed (Behavior.bot_apply b)).le)
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp hb))

private theorem constructor_le {v : Behavior} (hv : Polynomial.ConstructorJoin booxArity v)
    {x : Completion} (h : ∀ b, box b ≤ v → embed (box b) ≤ x) : embed v ≤ x := by
  induction hv with
  | bot => exact embed_bot_le _
  | @head v i xs hlen heval =>
    have hn : xs.length = 1 := hlen
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    have he : v = box b := by
      apply Behavior.ext
      intro f
      have hh := heval (fun _ => f)
      simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
        List.nil_append, Behavior.applyList, Behavior.box_apply] using hh
    exact (congrArg embed he).trans_le (h b he.ge)
  | sup ha hb ia ib =>
    rw [embed_sup]
    exact sup_le (ia fun b h' => h b (h'.trans le_sup_left))
      (ib fun b h' => h b (h'.trans le_sup_right))

/-- A proper BOOX output is covered by its individual pure boxes. -/
theorem boox_le {b : Behavior} {x : Completion} (hn : ap rawBoox b ≠ Top.top)
    (h : ∀ a, box a ≤ ap rawBoox b → embed (box a) ≤ x) :
    embed (ap rawBoox b) ≤ x := by
  have hv : Polynomial.Valid booxArity b := by
    by_contra hh
    exact hn ((Polynomial.cast booxArity).rejects_invalid b hh)
  intro args ha
  obtain ⟨v, hc, hl, ht⟩ := Polynomial.constructor_join_profile_cover
    (Polynomial.cast booxArity) (Polynomial.raw_traceCover _ _) hv args ha
  exact constructor_le hc (fun a h' => h a (h'.trans hl)) ht

/-- Exact residual at every proper bound, including every enumeration. -/
theorem bind_residual (r : Behavior) {x : Completion} (hx : ¬ TOP ≤ x) :
    ruleStep Set.univ (embed (bind r)) x =
      enumeration (fun a => embed (ap r a) ≤ x) := by
  apply le_antisymm
  · apply ruleStep_le.mpr
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    have hb := (embed_app_le le_rfl b.property).trans hy
    rw [bind_apply] at hb
    refine ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans (boox_le ?_ ?_)
    · intro h
      rw [h, Behavior.top_apply] at hb
      exact hx hb
    · intro a ha
      have hh := Behavior.app_mono ha (le_refl r)
      rw [Behavior.box_apply] at hh
      exact le_iSup_of_le a (le_iSup_of_le (((embed_le_iff _ _).mpr hh).trans hb) le_rfl)
  · refine enumeration_le.mpr fun a ha => ruleStep_le.mp le_rfl _ (Set.mem_univ _) ?_
    rw [app_embed, bind_box]
    exact ha

def wellFoundedPart (r : Behavior) := inductiveSup Set.univ (embed (bind r))

theorem wellFoundedPart_eq (r : Behavior) :
    wellFoundedPart r = enumeration (fun a => embed (ap r a) ≤ wellFoundedPart r) := by
  have h : wellFoundedPart r ≤ enumeration (fun _ => True) := by
    apply sInf_le
    change ∀ y ∈ Set.univ, app (embed (bind r)) y ≤ enumeration (fun _ => True) → _
    apply ruleStep_le.mp
    rw [bind_residual r (enumeration_proper _)]
    exact enumeration_le.mpr fun b _ => le_iSup_of_le b (le_iSup_of_le trivial le_rfl)
  have hp : ¬ TOP ≤ wellFoundedPart r := fun hh => enumeration_proper _ (hh.trans h)
  have he := covariantSup_eq (embed (bind r)) (embed (Algebra.denote .identity))
  rw [covariantSup_identity, identity_apply] at he
  exact he.trans (bind_residual r hp)

theorem bind_reflect (r : Behavior) (x : Completion) :
    x ≤ wellFoundedPart r ↔ app (app (embed rawBoox) x) (embed r) ≤ wellFoundedPart r := by
  have h : app (embed (bind r)) x = app (app (embed rawBoox) x) (embed r) := by
    approximate_completion
    exact bind_apply _ _
  exact ((bind_additive r).reflect_identity x).trans (by rw [h]; rfl)

end Hstar.Observation.Completion
