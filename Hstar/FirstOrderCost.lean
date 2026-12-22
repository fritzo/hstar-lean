module

public import Hstar.CostWitness
public import Hstar.TagDegree
import Hstar.ArrowDegree
public import Hstar.TestableNat
import Hstar.NatContextDegree
import Hstar.ProductDegree

/-!
# Exact join degree of first-order data

Count one for each Boolean or natural, add at products and take the
maximum at sums. One more than this count is the exact degree of the
cast, and bounds every subsequent consumer.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

variable {a b : Behavior} {k l : Nat}

theorem CostWitness.tag {f good bad : Behavior}
    (law : ContextDegree.TagLaw a b f) (ha : IsClosure a) (hb : IsClosure b)
    (p q : Behavior) (decode : ∀ u, app (app (app f u) p) q = u)
    (h : CostWitness k a good bad) : CostWitness k b good bad := by
  obtain ⟨ι, s, v, g, hc, hk, hg, he, hu⟩ := h
  let d := Algebra.comp (evalAt q) (evalAt p)
  have hd : JoinDegree 1 d := (JoinDegree.evalAt_degree q).comp (JoinDegree.evalAt_degree p)
  have hd' (u) : app (Algebra.comp g d) (app f u) = app g u := by
    unfold d
    rw [Behavior.comp_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply, decode]
  refine ⟨ι, s, fun i => app f (v i), Algebra.comp g d, hc, hk, hg.comp hd, ?_, ?_⟩
  · have hn := Finset.card_pos.mp (hc.symm ▸ hk : 0 < s.card)
    rwa [law.image ha hb v hn, hd']
  intro i hi
  obtain ⟨y, hy, hle, hm⟩ := hu i hi
  exact ⟨app f y, law.closed _ hy, (hd' _).le.trans hle,
    fun j hj e => app_mono le_rfl (hm j hj e)⟩

structure FirstOrderCost (k : Nat) (a : Behavior) : Prop where
  closed : IsClosure a
  upper : ContextDegree k a
  pass : CostWitness k a I ⊥
  error : CostWitness (k + 1) a TOP I

namespace FirstOrderCost

theorem pos (h : FirstOrderCost k a) : 0 < k := by
  obtain ⟨_, _, _, _, _, hk, _⟩ := h.pass
  exact hk

theorem bool : FirstOrderCost 1 boolCast := by
  let g := Algebra.comp (evalAt I) (evalAt I)
  have hg : JoinDegree 1 g := (JoinDegree.evalAt_degree I).comp (JoinDegree.evalAt_degree I)
  have he (x) : app g x = app (app x I) I := by
    unfold g
    rw [Behavior.comp_apply, evalAt_apply, evalAt_apply]
  have h := CostWitness.atom hg boolCast_k boolCast_false
    (by rw [k_sup_false, boolCast_join]) boolCast_bot
    (by rw [he, bot_apply, bot_apply]) (by rw [he, top_apply, top_apply])
    (by rw [he, k_apply]) (by rw [he, falseSelector_apply])
  exact ⟨closure_boolCast, ContextDegree.bool, h.1, h.2⟩

theorem nat : FirstOrderCost 1 natType := by
  let g := Algebra.comp (evalAt (app K I)) (evalAt I)
  have hg : JoinDegree 1 g := (JoinDegree.evalAt_degree _).comp (JoinDegree.evalAt_degree _)
  have he (x) : app g x = app (app x I) (app K I) := by
    unfold g
    rw [Behavior.comp_apply, evalAt_apply, evalAt_apply]
  have h₀ := natType_numeral 0
  have h₁ : app natType (inr ⊥) = inr ⊥ := (natType_fixed_iff _).mpr
    (.inr (.inr (.inr ⟨_, rfl, (natType_fixed_iff _).mpr (.inr (.inl rfl))⟩)))
  have h := CostWitness.atom hg h₀ h₁ (natType_mixed _) ((natType_fixed_iff _).mpr (.inr (.inl rfl)))
    (by rw [he, bot_apply, bot_apply]) (by rw [he, top_apply, top_apply])
    (by rw [he, numeral, k_apply]) (by rw [he, inr_apply, k_apply])
  exact ⟨natType_isClosure, ContextDegree.nat, h.1, h.2⟩

theorem prod (ha : FirstOrderCost k a) (hb : FirstOrderCost l b) :
    FirstOrderCost (k + l) (prodType a b) := by
  refine ⟨closure_intersection _ _, ha.upper.prod hb.upper ha.closed hb.closed ha.pos,
    ha.pass.prod hb.pass ha.closed hb.closed, ?_⟩
  rw [Nat.add_assoc]
  exact ha.pass.prod hb.error ha.closed hb.closed

private theorem tag {f : Behavior} (ha : FirstOrderCost k a) (hb : IsClosure b)
    (hu : ContextDegree k b) (law : ContextDegree.TagLaw a b f)
    (he : ∀ x, app (app (app f x) I) I = x) : FirstOrderCost k b :=
  ⟨hb, hu, ha.pass.tag law ha.closed hb I I he, ha.error.tag law ha.closed hb I I he⟩

theorem maybe (ha : FirstOrderCost k a) : FirstOrderCost k (maybeType a) := by
  apply ha.tag (closure_intersection _ _) (ha.upper.maybe ha.closed ha.pos)
    (ContextDegree.TagLaw.maybe ha.closed)
  intro x
  change app (app (inr x) I) I = x
  rw [inr_apply, Behavior.identity_apply]

theorem sum (ha : FirstOrderCost k a) (hb : FirstOrderCost l b) :
    FirstOrderCost (max k l) (sumType a b) := by
  have hu := ha.upper.sum hb.upper ha.closed hb.closed ha.pos
  rcases le_total k l with h | h
  · rw [max_eq_right h] at hu ⊢
    apply hb.tag (closure_intersection _ _) hu (ContextDegree.TagLaw.right ha.closed hb.closed)
    intro x
    change app (app (inr x) I) I = x
    rw [inr_apply, Behavior.identity_apply]
  · rw [max_eq_left h] at hu ⊢
    apply ha.tag (closure_intersection _ _) hu (ContextDegree.TagLaw.left ha.closed hb.closed)
    intro x
    change app (app (inl x) I) I = x
    rw [inl_apply, Behavior.identity_apply]

theorem degree_iff (h : FirstOrderCost k a) :
    JoinDegree l a ↔ k + 1 ≤ l := by
  refine ⟨h.error.lower (fun he => Verdict.identity_ne_top (le_antisymm _root_.le_top he)), ?_⟩
  intro hl
  have he : Algebra.comp I a = a := by
    apply Behavior.ext
    intro x
    rw [Behavior.comp_apply, Behavior.identity_apply]
  simpa only [he] using (h.upper.degree I).mono hl

end FirstOrderCost
end Hstar.TypeConstruction
