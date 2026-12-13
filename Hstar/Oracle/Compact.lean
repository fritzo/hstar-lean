module

public import Hstar.DataConstructors
public import Mathlib.Order.CompactlyGenerated.Basic
import Hstar.Oracle.Transfer
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedOrder

/-! # The only compact completed observation is bottom -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.Quoting (konst konst_succ_apply)
open TopChain

local notation "TOP" => (Top.top : Behavior)

private theorem delayed (m : ℕ) :
    (⨆ n, embed (konst m (chain n))) = embed TOP := by
  induction m with
  | zero => exact iSup_embed_chain
  | succ m ih =>
    apply ext_app
    intro x
    rw [top_apply]
    apply le_antisymm (le_embed_top _)
    rw [← ih]
    refine iSup_le fun n => ?_
    have h := embed_app_le (le_iSup (fun i => embed (konst (m + 1) (chain i))) n)
      (embed_bot_le x)
    rwa [konst_succ_apply] at h

private theorem delayed_mono (m : ℕ) : Monotone fun n => embed (konst m (chain n)) := by
  intro i j hij
  apply (embed_le_iff _ _).mpr
  induction m with
  | zero => exact monotone_chain hij
  | succ m ih => exact Behavior.app_mono le_rfl ih

private theorem escape (t : Code) (m : ℕ) (ht : Succeeds t (List.replicate m .top))
    (n : ℕ) (h : Behavior.ofCode t ≤ konst m (chain n)) : False := by
  induction m generalizing t with
  | zero =>
    have he := equiv_top_of_all_stacks (t := t) (fun args => by
      simpa using ht.append args)
    exact chain_ne_top n (le_antisymm _root_.le_top
      (le_trans (show TOP ≤ Behavior.ofCode t from he.2) h))
  | succ m ih =>
    rw [List.replicate_succ] at ht
    apply ih (.app t .top) (.app ht)
    have hh := Behavior.app_mono h (le_refl TOP)
    rw [konst_succ_apply] at hh
    exact hh

/-- Delay the chain covering TOP until a successful head has consumed
enough TOP arguments. No finite stage can cover that head. -/
theorem isCompactElement_iff_bot (x : Completion) : IsCompactElement x ↔ x = ⊥ := by
  refine ⟨fun hx => le_antisymm ?_ _root_.bot_le, by rintro rfl; exact .bot⟩
  intro args ha
  obtain ⟨b, hb, h⟩ := x.covered ha
  exfalso
  revert hb h
  induction b using Quotient.inductionOn with | h t
  intro hb h
  obtain ⟨m, hm⟩ := Probe.converges (show Probe t args from hb)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isCompactElement_iff_le_of_directed_sSup_le x).mp hx
    _ (Set.range_nonempty _) (delayed_mono m).directed_le.directedOn_range
    (by rw [sSup_range, delayed]; exact le_embed_top x)
  exact escape t m hm n ((embed_le_iff _ _).mp (h.trans hn))

/-- A box passes one entire completed witness to its consumer. -/
def boxes (w : Set Completion) : Completion :=
  ⨆ x ∈ w, app (embed (Algebra.denote .box)) x

theorem boxes_eq_below (w : Set Completion) :
    boxes w = ⨆ b : Behavior, ⨆ (_ : ∃ x ∈ w, embed b ≤ x), embed (Behavior.box b) := by
  refine le_antisymm (iSup_le fun x => iSup_le fun hx => ?_) ?_
  · rw [app_right]
    exact iSup_le fun b => le_iSup_of_le b.val
      (le_iSup_of_le ⟨x, hx, b.property⟩ le_rfl)
  · refine iSup_le fun b => iSup_le fun h => ?_
    obtain ⟨x, hx, hb⟩ := h
    exact le_iSup_of_le x (le_iSup_of_le hx (embed_app_le le_rfl hb))

theorem compact_downset_counterexample :
    ∃ u v : Set Completion,
      {b | IsCompactElement b ∧ ∃ x ∈ u, b ≤ x} =
        {b | IsCompactElement b ∧ ∃ x ∈ v, b ≤ x} ∧ boxes u ≠ boxes v := by
  refine ⟨{embed ⊥}, {embed TOP}, ?_, ?_⟩
  · ext b
    simp only [Set.mem_ofPred_eq, isCompactElement_iff_bot, Set.mem_singleton_iff,
      exists_eq_left]
    by_cases hb : b = ⊥ <;> simp [hb]
  · simp only [boxes, iSup_singleton, app_embed]
    intro h
    have he : Behavior.box ⊥ = Behavior.box TOP := embedding.injective h
    have hi := congrArg (fun b => Behavior.app b (Algebra.denote .identity)) he
    exact Behavior.bot_ne_top (by simpa only [Behavior.box_identity] using hi)

end Hstar.Observation.Completion
