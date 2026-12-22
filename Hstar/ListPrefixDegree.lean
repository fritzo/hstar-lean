module

public import Hstar.FirstOrderCost
public import Hstar.ListSelection
import Hstar.ArrowDegree
import Hstar.ProductDegree

/-!
# Exact degree of Scott list prefixes

Pad the last head with an ignored tail. The same lower witnesses also
work when the tail has the full recursive list type.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

variable {k l : Nat} {a b good bad : Behavior}

theorem CostWitness.pad (h : CostWitness k a good bad) (ha : IsClosure a) (hb : IsClosure b) :
    CostWitness k (prodType a b) good bad := by
  obtain ⟨ι, s, v, g, hc, hk, hg, he, hu⟩ := h
  let w := fun i => Algebra.pair (v i) TOP
  have hf (x y : Behavior) :
      app (Algebra.comp g (evalAt K)) (Algebra.pair x y) = app g x := by
    rw [Behavior.comp_apply, evalAt_apply, pair_k_apply]
  refine ⟨ι, s, w, Algebra.comp g (evalAt K), hc, hk,
    hg.comp (JoinDegree.evalAt_degree _), ?_, ?_⟩
  · rwa [prod_sup ha hb w v (fun _ => TOP) (fun _ _ => rfl), hf]
  intro i hi
  obtain ⟨y, hy, hy', hle⟩ := hu i hi
  exact ⟨Algebra.pair y TOP, (prodType_fixed_iff ha hb).mpr
    (.inr ⟨_, _, rfl, hy, le_antisymm _root_.le_top (hb.extensive _)⟩),
    (hf _ _).le.trans hy', fun j hj e => app_mono (app_mono le_rfl (hle j hj e)) le_rfl⟩

theorem CostWitness.maybe (h : CostWitness k a good bad) (ha : IsClosure a) :
    CostWitness k (maybeType a) good bad := by
  apply h.tag (ContextDegree.TagLaw.maybe ha) ha (closure_intersection _ _) I I
  intro x
  change app (app (inr x) I) I = x
  rw [inr_apply, Behavior.identity_apply]

namespace FirstOrderCost

theorem list_prefix (h : FirstOrderCost k a) (n : Nat) :
    FirstOrderCost (k * (n + 1)) (listPrefix a (n + 1)) := by
  induction n with
  | zero =>
    have ht := listPrefix_closure a 0
    have hu : ContextDegree 0 (listPrefix a 0) := by
      intro ι s v
      exact ObservationBound.exact_of_subset (Finset.empty_subset _) (by simp)
        (by simp [listPrefix, top_apply])
    rw [Nat.mul_one, listPrefix]
    exact FirstOrderCost.maybe ⟨closure_intersection _ _,
      h.upper.prod hu h.closed ht h.pos, h.pass.pad h.closed ht, h.error.pad h.closed ht⟩
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, listPrefix]
    exact (h.prod ih).maybe

theorem prefix_degree_iff (h : FirstOrderCost k a) (n : Nat) :
    JoinDegree l (listPrefix a (n + 1)) ↔ k * (n + 1) + 1 ≤ l :=
  (h.list_prefix n).degree_iff

theorem list_consumer (h : FirstOrderCost k a) (n : Nat) (g : Behavior)
    (hg : ∀ x, app g (app (listPrefix a (n + 1)) x) = app g x) :
    JoinDegree (k * (n + 1) + 1) (Algebra.comp g (listType a)) := by
  have he : Algebra.comp g (listType a) = Algebra.comp g (listPrefix a (n + 1)) := by
    apply Behavior.ext
    intro x
    rw [Behavior.comp_apply, Behavior.comp_apply, ← hg (app (listType a) x),
      listPrefix_apply_listType h.closed]
  rw [he]
  exact (h.list_prefix n).upper.degree g

theorem list_witness (h : FirstOrderCost k a) (n : Nat) :
    CostWitness (k * (n + 1) + 1) (listType a) TOP I := by
  induction n with
  | zero =>
    rw [Nat.mul_one, listType_unfold]
    exact (h.error.pad h.closed (listType_isClosure _)).maybe (closure_intersection _ _)
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k * (n + 1)), Nat.add_assoc, listType_unfold]
    exact (h.pass.prod ih h.closed (listType_isClosure _)).maybe (closure_intersection _ _)

theorem list_unbounded (h : FirstOrderCost k a) (l : Nat) : ¬ JoinDegree l (listType a) := by
  intro hd
  have hl := (h.list_witness l).lower
    (fun e => Verdict.identity_ne_top (le_antisymm _root_.le_top e)) hd
  have := Nat.mul_le_mul_right (l + 1) h.pos
  omega

end FirstOrderCost
end Hstar.TypeConstruction
