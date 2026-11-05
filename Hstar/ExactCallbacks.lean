module

public import Hstar.CallbackReconstruction
import Hstar.PermutationReconstruction

/-!
# Exact witnesses for correlated callback reconstruction

An exact generated witness permits cancellation of r (s x) inside any
monotone continuation, including one that itself uses r and s. This is a
reconstruction rule with one shared pair, not separate component coverage.
Every finite section-headed callback also has an exact old-family witness.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation.Behavior

def ExactMayCovered (f : Behavior → Behavior → Behavior) : Prop :=
  ∀ r s : Behavior, Algebra.Admissible r s → f r s ≠ ⊥ →
    ∃ p : PairData, GeneratedPair p ∧
      Algebra.comp p.1 p.2 = Algebra.denote .identity ∧ f p.1 p.2 ≠ ⊥

private theorem ne_bot_of_le {a b : Behavior} (h : a ≤ b) (ha : a ≠ ⊥) : b ≠ ⊥ := by
  intro hb
  exact ha ((h.trans_eq hb).antisymm _root_.bot_le)

theorem ExactMayCovered.constant (x : Behavior) : ExactMayCovered (fun _ _ => x) := by
  intro _ _ _ hx
  exact ⟨(Algebra.denote .identity, Algebra.denote .identity), identity_pair_generated,
    Algebra.identity_comp _, hx⟩

theorem ExactMayCovered.join {f g : Behavior → Behavior → Behavior}
    (hf : ExactMayCovered f) (hg : ExactMayCovered g) :
    ExactMayCovered (fun r s => f r s ⊔ g r s) := by
  intro r s hadm h
  by_cases hfb : f r s = ⊥
  · have hgb : g r s ≠ ⊥ := by simpa only [hfb, bot_sup_eq] using h
    obtain ⟨p, hp, he, hh⟩ := hg r s hadm hgb
    exact ⟨p, hp, he, ne_bot_of_le le_sup_right hh⟩
  · obtain ⟨p, hp, he, hh⟩ := hf r s hadm hfb
    exact ⟨p, hp, he, ne_bot_of_le le_sup_left hh⟩

/-- Cancellation preserves all other occurrences of the pair in the continuation. -/
theorem ExactMayCovered.cancel {f : Behavior → Behavior → Behavior}
    {c : Behavior → Behavior → Behavior → Behavior}
    (hmono : ∀ r s, Monotone (c r s))
    (h : ExactMayCovered (fun r s => c r s (f r s))) :
    ExactMayCovered (fun r s => c r s (app r (app s (f r s)))) := by
  intro r s hadm hobs
  have hu := (Algebra.admissible_iff r s).mp hadm (f r s)
  obtain ⟨p, hp, he, hh⟩ := h r s hadm (ne_bot_of_le (hmono r s hu) hobs)
  refine ⟨p, hp, he, ?_⟩
  have hc := congrArg (fun q : Behavior => app q (f p.1 p.2)) he
  rw [comp_apply, identity_apply] at hc
  change c p.1 p.2 (app p.1 (app p.2 (f p.1 p.2))) ≠ ⊥
  rwa [hc]

/-- Joining section results is bounded by the section of the joined inputs.
Generated sections preserve joins, so the exact witness restores this bound. -/
theorem ExactMayCovered.cancelJoin {f g : Behavior → Behavior → Behavior}
    {c : Behavior → Behavior → Behavior → Behavior}
    (hmono : ∀ r s, Monotone (c r s))
    (h : ExactMayCovered (fun r s => c r s (f r s ⊔ g r s))) :
    ExactMayCovered (fun r s => c r s (app r (app s (f r s) ⊔ app s (g r s)))) := by
  intro r s hadm hobs
  have hs : app s (f r s) ⊔ app s (g r s) ≤ app s (f r s ⊔ g r s) :=
    sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)
  have hu : app r (app s (f r s) ⊔ app s (g r s)) ≤ f r s ⊔ g r s :=
    (app_mono le_rfl hs).trans ((Algebra.admissible_iff r s).mp hadm _)
  obtain ⟨p, hp, he, hh⟩ := h r s hadm (ne_bot_of_le (hmono r s hu) hobs)
  refine ⟨p, hp, he, ?_⟩
  have hc := congrArg (fun q : Behavior => app q (f p.1 p.2 ⊔ g p.1 p.2)) he
  rw [comp_apply, identity_apply] at hc
  change c p.1 p.2 (app p.1 (app p.2 (f p.1 p.2) ⊔ app p.2 (g p.1 p.2))) ≠ ⊥
  rw [← hp.preservesJoin.2, hc]
  exact hh

def postIter : Nat → PairData → PairData
  | 0, p => p
  | n + 1, p => postPair (postIter n p)

theorem postIter_generated (n : Nat) {p : PairData} (hp : GeneratedPair p) :
    GeneratedPair (postIter n p) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.post

theorem postIter_exact (n : Nat) {p : PairData}
    (hp : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    Algebra.comp (postIter n p).1 (postIter n p).2 = Algebra.denote .identity := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    apply ext
    intro f
    apply ext
    intro x
    change app (app (Algebra.comp (app (Algebra.denote .b) (postIter n p).1)
      (app (Algebra.denote .b) (postIter n p).2)) f) x = app (app (Algebra.denote .identity) f) x
    rw [comp_apply, identity_apply]
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) (postIter n p).1)
      (Algebra.app (Algebra.app (Algebra.denote .b) (postIter n p).2) f)) x = _
    rw [Algebra.b_apply, Algebra.b_apply]
    change app (postIter n p).1 (app (postIter n p).2 (app f x)) = app f x
    have hh := congrArg (fun q : Behavior => app q (app f x)) ih
    simpa only [comp_apply, identity_apply] using hh

theorem postIter_section_applyList (n : Nat) (p : PairData) (f : Behavior)
    (xs : List Behavior) (hlen : xs.length = n) :
    applyList (app (postIter n p).2 f) xs = app p.2 (applyList f xs) := by
  induction n generalizing f xs with
  | zero => have he : xs = [] := List.length_eq_zero_iff.mp hlen; subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      change applyList (app (app (app (Algebra.denote .b) (postIter n p).2) f) x) xs = _
      have he : app (app (app (Algebra.denote .b) (postIter n p).2) f) x =
          app (postIter n p).2 (app f x) := Algebra.b_apply _ _ _
      rw [he, ih (app f x) xs (Nat.succ.inj hlen)]
      rfl

theorem pull_ne_bot (x : Behavior) : app pull x ≠ ⊥ := by
  have hd : div ≠ (⊥ : Behavior) := by
    intro h
    have hh := congrArg (fun f : Behavior => app f ⊤) h
    rw [div_top, bot_apply] at hh
    exact bot_ne_top hh.symm
  apply ne_bot_of_le ?_ hd
  rw [pull_apply]
  exact le_sup_right

/-- The arity of the exact witness depends only on the number of arguments,
not on their values or on how they use the shared pair. -/
theorem section_head_exact_witness (args : PairData → List Behavior) (n : Nat)
    (hlen : ∀ p, (args p).length = n) :
    ∃ p : PairData, GeneratedPair p ∧ Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      applyList p.2 (args p) ≠ ⊥ := by
  cases n with
  | zero =>
    refine ⟨(push, pull), push_pull_generated, push_pull_pair, ?_⟩
    have he : args (push, pull) = [] := List.length_eq_zero_iff.mp (hlen _)
    rw [he]
    intro h
    have hh := congrArg (fun f : Behavior => app f ⊥) h
    exact pull_ne_bot ⊥ (by simpa only [applyList, bot_apply] using hh)
  | succ n =>
    let p := postIter n (push, pull)
    refine ⟨p, postIter_generated n push_pull_generated, postIter_exact n push_pull_pair, ?_⟩
    have hl := hlen p
    cases he : args p with
    | nil => rw [he] at hl; cases hl
    | cons f xs =>
      rw [applyList]
      change applyList (app (postIter n (push, pull)).2 f) xs ≠ ⊥
      rw [postIter_section_applyList n (push, pull) f xs (by rw [he] at hl; exact Nat.succ.inj hl)]
      exact pull_ne_bot _

theorem exactMayCovered_section_head (bs : BohmArgs 2) :
    ExactMayCovered (fun r s => (Bohm.head 0 bs).denote (pairEnv r s)) := by
  intro _ _ _ _
  obtain ⟨p, hp, he, hh⟩ := section_head_exact_witness
    (fun p => bs.values (pairEnv p.1 p.2)) bs.elems.length
    (fun _ => by rw [BohmArgs.values_elems, List.length_map])
  refine ⟨p, hp, he, ?_⟩
  change (Bohm.head 0 bs).denote (pairEnv p.1 p.2) ≠ ⊥
  rw [Bohm.denote_head_values]
  exact hh

end Hstar.Observation.Behavior
