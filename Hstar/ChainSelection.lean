module

public import Hstar.SelectionBound
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Selecting functions along chains of arguments

A monotone output predicate first becomes true at a least position of an
increasing sequence, if ever. One input attaining that position witnesses
the predicate everywhere along the sequence.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

/-- Cover the range of a cast by m increasing sequences. -/
def ChainCover (m : Nat) (a : Behavior) : Prop :=
  ∃ c : Fin m → Nat → Behavior, (∀ i, Monotone (c i)) ∧
    ∀ x, ∃ i n, c i n = app a x

/-- Monotone predicates sufficient to compare closed outputs. -/
def OrderTests (k : Nat) (b : Behavior) : Prop :=
  ∃ p : Fin k → Behavior → Prop, (∀ i, Monotone (p i)) ∧
    ∀ x y, app b x = x → app b y = y → (∀ i, p i x → p i y) → x ≤ y

variable {a b : Behavior} {m k : Nat}

private theorem first_true {ι : Type} (p : ι → Nat → Prop) (hp : ∀ i, Monotone (p i)) :
    ∃ s : Finset ι, s.card ≤ 1 ∧ ∀ i n, p i n → ∃ j ∈ s, p j n := by
  classical
  by_cases h : ∃ n, ∃ i, p i n
  · obtain ⟨j, hj⟩ := Nat.find_spec h
    exact ⟨{j}, by simp, fun i n hi => ⟨j, by simp, hp j (Nat.find_min' h ⟨i, hi⟩) hj⟩⟩
  exact ⟨∅, by simp, fun i n hi => (h ⟨n, i, hi⟩).elim⟩

theorem SelectionBound.arrow_chains (hc : ChainCover m a) (hp : OrderTests k b)
    (ha : IsClosure a) (hb : IsClosure b) :
    SelectionBound (m * k) (TypeConstruction.arrow a b) := by
  classical
  obtain ⟨c, hmono, hcover⟩ := hc
  obtain ⟨p, htest, hle⟩ := hp
  intro ι v
  have pick (r : Fin m × Fin k) := first_true
    (fun i n => p r.2 (app b (app (v i) (c r.1 n))))
    (fun _ _ _ h => htest _ (app_mono le_rfl (app_mono le_rfl (hmono _ h))))
  choose s hs he using pick
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · simpa using Finset.card_biUnion_le_card_mul Finset.univ s 1 (fun i _ => hs i)
  intro y hy hl i
  apply le_of_app_le
  intro x
  obtain ⟨j, n, hn⟩ := hcover x
  have hf := congrArg (fun f => app f x) hy
  rw [arrow_apply] at hf
  refine (app_mono le_rfl (ha.extensive x)).trans ((hb.extensive _).trans ?_)
  refine hle _ _ (hb.idempotent _) ((congrArg (app b) hf.symm).trans
    ((hb.idempotent _).trans hf)) ?_
  intro r hr
  rw [← hn] at hr
  obtain ⟨u, hu, hu'⟩ := he (j, r) i n hr
  have hv := hl u (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hu⟩)
  exact htest r ((app_mono le_rfl (app_mono hv hn.le)).trans_eq hf) hu'

theorem ChainCover.bool : ChainCover 2 boolCast := by
  let c (i : Fin 2) (n : Nat) : Behavior :=
    if n = 0 then ⊥ else if n = 1 then (if i = 0 then K else F) else TOP
  refine ⟨c, ?_, ?_⟩
  · intro i n m h
    unfold c
    by_cases hn : n = m
    · rw [hn]
    split_ifs <;> first | exact _root_.bot_le | exact _root_.le_top | omega
  · intro x
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with h | h | h | h
    · exact ⟨0, 0, h.symm⟩
    · exact ⟨0, 1, h.symm⟩
    · exact ⟨1, 1, h.symm⟩
    · exact ⟨0, 2, h.symm⟩

theorem OrderTests.bool : OrderTests 2 boolCast := by
  refine ⟨fun i x => (if i = 0 then K else F) ≤ x, fun _ _ _ h e => e.trans h, ?_⟩
  intro x y hx hy h
  have hk : K ≤ x → K ≤ y := h 0
  have hf : F ≤ x → F ≤ y := h 1
  rcases (boolCast_fixed_iff _).mp hx with rfl | rfl | rfl | rfl
  · exact _root_.bot_le
  · exact hk le_rfl
  · exact hf le_rfl
  · have hj := sup_le (hk _root_.le_top) (hf _root_.le_top)
    rw [k_sup_false] at hj
    exact boolCast_join.ge.trans ((app_mono le_rfl hj).trans_eq hy)

theorem boolArrow_selection : SelectionBound 4 (arrow boolCast boolCast) :=
  SelectionBound.arrow_chains ChainCover.bool OrderTests.bool closure_boolCast closure_boolCast

end Hstar.TypeConstruction
