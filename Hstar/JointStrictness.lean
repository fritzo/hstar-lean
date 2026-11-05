module

public import Hstar.HeadExposure
import Hstar.BohmStrictness
import Hstar.GenericHeadTests

/-!
# Uniform strictness in two independent untyped holes is degenerate

If setting either of two distinct holes to BOT forces BOT regardless of
the other inputs, every input vector gives BOT. A symbolic successful head
can depend first on only one hole, so killing a different hole would retain
that successful head. This applies to arbitrary programs, including joins
and recursion, without a linearity assumption.
-/

@[expose] public section

namespace Hstar.Observation.HeadExpr

def StrictIn {count : Nat} (c : HeadExpr (Fin count)) (hole : Fin count) : Prop :=
  ∀ env : Fin count → Behavior, env hole = ⊥ → c.eval env = ⊥

def JointRobust {count : Nat} (c : HeadExpr (Fin count)) : Prop :=
  ∀ env : Fin count → Behavior, (∀ hole, env hole ≠ ⊥) → c.eval env ≠ ⊥

def killedEnv {count : Nat} (hole : Fin count) : Fin count → Behavior :=
  fun j => if j = hole then ⊥ else ⊤

/-- It suffices to test the vectors with one BOT and all other holes TOP. -/
theorem bot_of_all_killed {count : Nat} (c : HeadExpr (Fin count)) (hc : 2 ≤ count)
    (hs : ∀ hole, c.eval (killedEnv hole) = ⊥) (env : Fin count → Behavior) :
    c.eval env = ⊥ := by
  have ht : c.eval (fun _ => ⊤) = ⊥ := by
    by_contra ht
    obtain ⟨n, result, h⟩ := c.hasHead_iff_top_ne_bot.mpr ht
    have hex : ∃ hole : Fin count,
        result.eval (Sum.elim (killedEnv hole) (fun _ => ⊤)) = ⊤ := by
      cases result with
      | top => exact ⟨⟨0, by omega⟩, rfl⟩
      | var a args =>
        cases a with
        | inr i => exact ⟨⟨0, by omega⟩, Behavior.applyList_top _⟩
        | inl selected =>
          have hn : ∃ hole : Fin count, hole ≠ selected := by
            by_cases hz : selected.val = 0
            · refine ⟨⟨1, by omega⟩, ?_⟩
              intro h
              have hv := congrArg Fin.val h
              change 1 = selected.val at hv
              omega
            · refine ⟨⟨0, by omega⟩, ?_⟩
              intro h
              exact hz (congrArg Fin.val h).symm
          obtain ⟨hole, hn⟩ := hn
          refine ⟨hole, ?_⟩
          change Behavior.applyList (killedEnv hole selected) _ = ⊤
          simp only [killedEnv, Ne.symm hn, ite_false, Behavior.applyList_top]
    obtain ⟨hole, hr⟩ := hex
    have hb := h.bound (killedEnv hole)
    rw [hr, hs hole, Behavior.applyList_bot] at hb
    exact top_ne_bot (hb.antisymm _root_.bot_le)
  exact ((c.eval_mono (fun _ => _root_.le_top)).trans_eq ht).antisymm _root_.bot_le

theorem bot_of_strict_each {count : Nat} (c : HeadExpr (Fin count)) (hc : 2 ≤ count)
    (hs : ∀ hole, c.StrictIn hole) (env : Fin count → Behavior) : c.eval env = ⊥ := by
  apply c.bot_of_all_killed hc _ env
  intro hole
  exact hs hole (killedEnv hole) (by simp [killedEnv])

theorem not_jointRobust_of_strict_each {count : Nat} (c : HeadExpr (Fin count))
    (hc : 2 ≤ count) (hs : ∀ hole, c.StrictIn hole) : ¬ c.JointRobust := by
  intro hr
  exact hr (fun _ => ⊤) (fun _ => top_ne_bot) (c.bot_of_strict_each hc hs _)

/-- The obstruction already occurs at a finite TOP-free input vector. -/
theorem strict_each_identity_counterexample {count : Nat} (c : HeadExpr (Fin count))
    (hc : 2 ≤ count) (hs : ∀ hole, c.StrictIn hole) :
    c.eval (fun _ => Algebra.denote .identity) = ⊥ ∧
      (Algebra.denote (.identity : Term) : Behavior) ≠ ⊥ := by
  refine ⟨c.bot_of_strict_each hc hs _, ?_⟩
  intro h
  have hh := congrArg (fun f : Behavior => Behavior.app f ⊤) h
  rw [Behavior.identity_apply, Behavior.bot_apply] at hh
  exact top_ne_bot hh

end Hstar.Observation.HeadExpr
