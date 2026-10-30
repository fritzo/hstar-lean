module

public import Hstar.ExactCallbackInduction
public import Hstar.DeflationJoin

/-!
# Pulling joined section trees through a retraction

The source retraction need not preserve joins. Monotonicity of its section
bounds the entire tree at once. For an exact generated witness both
components preserve joins, restoring equality with the pulled-back tree.
-/

@[expose] public section

namespace Hstar

inductive SectionTree : Bohm 2 → Bohm 2 → Prop where
  | bot : SectionTree .bot .bot
  | wrap (b : Bohm 2) : SectionTree (.head 0 (.cons b .nil)) b
  | join {a b c d : Bohm 2} : SectionTree a c → SectionTree b d → SectionTree (.join a b) (.join c d)

namespace SectionTree

open Observation (Behavior)
open Observation.Behavior

theorem section_bound {b c : Bohm 2} (h : SectionTree b c) (r s : Behavior) :
    b.denote (pairEnv r s) ≤ app s (c.denote (pairEnv r s)) := by
  induction h with
  | bot => rw [Bohm.denote_bot]; exact _root_.bot_le
  | wrap b =>
    rw [Bohm.denote_head_values]
    exact le_rfl
  | join _ _ ha hb =>
    rw [Bohm.denote_join, Bohm.denote_join]
    exact sup_le (ha.trans (app_mono le_rfl le_sup_left)) (hb.trans (app_mono le_rfl le_sup_right))

theorem retraction_bound {b c : Bohm 2} (h : SectionTree b c) (r s : Behavior)
    (hadm : Algebra.Admissible r s) :
    app r (b.denote (pairEnv r s)) ≤ c.denote (pairEnv r s) :=
  (app_mono le_rfl (h.section_bound r s)).trans ((Algebra.admissible_iff r s).mp hadm _)

theorem generated_exact {b c : Bohm 2} (h : SectionTree b c)
    {p : PairData} (hp : GeneratedPair p)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    app p.1 (b.denote (pairEnv p.1 p.2)) = c.denote (pairEnv p.1 p.2) := by
  induction h with
  | bot => rw [Bohm.denote_bot, admissible_strict hp.admissible]
  | wrap b =>
    rw [Bohm.denote_head_values]
    change app p.1 (app p.2 (b.denote (pairEnv p.1 p.2))) = _
    have hh := congrArg (fun q : Behavior => app q (b.denote (pairEnv p.1 p.2))) he
    simpa only [Observation.Behavior.comp_apply, Observation.Behavior.identity_apply] using hh
  | join _ _ ha hb =>
    rw [Bohm.denote_join, hp.preservesJoin.1, ha, hb, Bohm.denote_join]

/-- The whole joined source tree is one application of the admissible
composite, even when the source retraction does not preserve joins. -/
theorem admissible_equality {b c : Bohm 2} (h : SectionTree b c) (r s : Behavior)
    (hadm : Algebra.Admissible r s) :
    app r (b.denote (pairEnv r s)) = app (Algebra.comp r s) (c.denote (pairEnv r s)) := by
  induction h with
  | bot =>
    rw [Bohm.denote_bot, admissible_strict hadm, Observation.Behavior.comp_apply]
    have hh := (Algebra.admissible_iff r s).mp hadm (⊥ : Behavior)
    exact ((show app r (app s ⊥) ≤ ⊥ from hh).antisymm _root_.bot_le).symm
  | wrap b =>
    rw [Bohm.denote_head_values, Observation.Behavior.comp_apply]
    rfl
  | join h₁ h₂ ha hb =>
    apply le_antisymm
    · rw [Observation.Behavior.comp_apply]
      exact app_mono le_rfl ((SectionTree.join h₁ h₂).section_bound r s)
    · rw [Bohm.denote_join, Bohm.denote_join, preservesJoin_of_le_identity _ hadm, ← ha, ← hb]
      exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem weight_bound {b c : Bohm 2} (h : SectionTree b c) : c.weight ≤ b.weight := by
  induction h with
  | bot => exact le_rfl
  | wrap b => change b.weight ≤ b.weight + 0 + 1 + 1; omega
  | join _ _ ha hb => exact Nat.add_le_add_right (Nat.add_le_add ha hb) 1

end SectionTree

namespace Observation.Behavior

/-- The continuation may contain further uses of both fields and of the pulled value. -/
theorem ExactMayCovered.sectionTree {b c : Bohm 2} (hbc : SectionTree b c)
    {cont : Behavior → Behavior → Behavior → Behavior}
    (hmono : ∀ r s, Monotone (cont r s))
    (h : ExactMayCovered (fun r s => cont r s (c.denote (pairEnv r s)))) :
    ExactMayCovered (fun r s => cont r s (app r (b.denote (pairEnv r s)))) := by
  intro r s hadm hobs
  have hh : cont r s (c.denote (pairEnv r s)) ≠ ⊥ := by
    intro hz
    apply hobs
    exact ((hmono r s (hbc.retraction_bound r s hadm)).trans_eq hz).antisymm _root_.bot_le
  obtain ⟨p, hp, he, hpos⟩ := h r s hadm hh
  refine ⟨p, hp, he, ?_⟩
  change cont p.1 p.2 (app p.1 (b.denote (pairEnv p.1 p.2))) ≠ ⊥
  rw [hbc.generated_exact hp he]
  exact hpos

theorem exactMayCovered_sectionTree_head {b c : Bohm 2} (hbc : SectionTree b c)
    (h : ExactMayCovered (fun r s => c.denote (pairEnv r s))) :
    ExactMayCovered (fun r s => (Bohm.head 1 (.cons b .nil)).denote (pairEnv r s)) := by
  have hh := ExactMayCovered.sectionTree hbc (cont := fun _ _ x => x) (fun _ _ => monotone_id) h
  simpa only [Bohm.denote_head_values, BohmArgs.values, applyList, pairEnv_one] using hh

end Observation.Behavior
end Hstar
