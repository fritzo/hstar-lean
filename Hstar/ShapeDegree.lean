module

public import Hstar.FirstOrderCost
public import Hstar.BoundedSelection
import Hstar.BoolArrowDegree

/-! # Computing the exact observation bound for first-order shapes -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

private def TwiceCost (w : Nat) (a : Behavior) : Prop :=
  ∃ k, w = 2 * k ∧ FirstOrderCost k a

private theorem TwiceCost.prod {m n : Nat} {a b : Behavior} (ha : TwiceCost m a) (hb : TwiceCost n b) :
    TwiceCost (max 1 (m + n)) (prodType a b) := by
  obtain ⟨k, rfl, hk⟩ := ha
  obtain ⟨l, rfl, hl⟩ := hb
  have := hk.pos
  exact ⟨k + l, by omega, hk.prod hl⟩

private theorem TwiceCost.sum {m n : Nat} {a b : Behavior} (ha : TwiceCost m a) (hb : TwiceCost n b) :
    TwiceCost (max 2 (max m n)) (sumType a b) := by
  obtain ⟨k, rfl, hk⟩ := ha
  obtain ⟨l, rfl, hl⟩ := hb
  have := hk.pos
  exact ⟨max k l, by omega, hk.sum hl⟩

private theorem TwiceCost.maybe {m : Nat} {a : Behavior} (ha : TwiceCost m a) :
    TwiceCost (max 2 m) (maybeType a) := by
  obtain ⟨k, rfl, hk⟩ := ha
  have := hk.pos
  exact ⟨k, by omega, hk.maybe⟩

private theorem FiniteShape.twice (s : FiniteShape) (h : s.FirstOrder) :
    TwiceCost s.width s.cast := by
  induction s with
  | bool => exact ⟨1, rfl, FirstOrderCost.bool⟩
  | prod _ _ ia ib => exact (ia h.1).prod (ib h.2)
  | sum _ _ ia ib => exact (ia h.1).sum (ib h.2)
  | maybe _ ia => exact (ia h).maybe
  | arrow => exact False.elim h

theorem FiniteShape.degree_iff (s : FiniteShape) (h : s.FirstOrder) (k : Nat) :
    JoinDegree k s.cast ↔ s.width / 2 + 1 ≤ k := by
  obtain ⟨m, hm, hc⟩ := s.twice h
  rw [hc.degree_iff, hm]
  omega

namespace BoundedShape

theorem cost (s : BoundedShape) (h : s.FirstOrder) : FirstOrderCost (s.width / 2) s.cast := by
  have he : TwiceCost s.width s.cast := by
    induction s with
    | finite a => exact a.twice h
    | nat => exact ⟨1, rfl, FirstOrderCost.nat⟩
    | prod _ _ ia ib => exact (ia h.1).prod (ib h.2)
    | sum _ _ ia ib => exact (ia h.1).sum (ib h.2)
    | maybe _ ia => exact (ia h).maybe
    | arrow => exact False.elim h
  obtain ⟨m, hm, hc⟩ := he
  rwa [show s.width / 2 = m by omega]

theorem degree_iff (s : BoundedShape) (h : s.FirstOrder) (k : Nat) :
    JoinDegree k s.cast ↔ s.width / 2 + 1 ≤ k := (s.cost h).degree_iff

theorem consumer_degree_iff (s : BoundedShape) (h : s.FirstOrder) (k : Nat) :
    (∀ g, JoinDegree k (Algebra.comp g s.cast)) ↔ s.width / 2 + 1 ≤ k := by
  constructor
  · intro hg
    have hi := hg (Algebra.denote Term.identity)
    have he : Algebra.comp (Algebra.denote Term.identity) s.cast = s.cast := by
      apply Behavior.ext
      intro x
      rw [Behavior.comp_apply, Behavior.identity_apply]
    rwa [he, s.degree_iff h] at hi
  · exact fun hl g => ((s.cost h).upper.degree g).mono hl

end BoundedShape

instance FiniteShape.decidableFirstOrder : (s : FiniteShape) → Decidable s.FirstOrder
  | .bool => isTrue trivial
  | .prod a b | .sum a b =>
    @instDecidableAnd a.FirstOrder b.FirstOrder a.decidableFirstOrder b.decidableFirstOrder
  | .maybe a => a.decidableFirstOrder
  | .arrow _ _ => isFalse id

instance BoundedShape.decidableFirstOrder : (s : BoundedShape) → Decidable s.FirstOrder
  | .finite a => a.decidableFirstOrder
  | .nat => isTrue trivial
  | .prod a b | .sum a b =>
    @instDecidableAnd a.FirstOrder b.FirstOrder a.decidableFirstOrder b.decidableFirstOrder
  | .maybe a => a.decidableFirstOrder
  | .arrow _ _ => isFalse id

namespace BoundedShape

def consumerBound (s : BoundedShape) : Nat :=
  match s with
  | .finite (.arrow .bool .bool) | .arrow .bool (.finite .bool) => 3
  | t => if t.FirstOrder then t.width / 2 + 1 else t.width

theorem consumer (s : BoundedShape) (g : Behavior) :
    JoinDegree s.consumerBound (Algebra.comp g s.cast) := by
  unfold consumerBound
  split
  · exact BoolArrow.consumer g
  · exact BoolArrow.consumer g
  split
  · rename_i h
    exact (s.cost h).upper.degree g
  exact s.sound.2.degree g

theorem consumer_comparison (s : BoundedShape) (f g z : Behavior) :
    app f (app s.cast (app Behavior.aConstructor g)) ≤ z ↔
      ∀ t : Finset JoinDegree.Instance, t.card ≤ s.consumerBound →
        app f (app s.cast (t.sup (JoinDegree.callback g))) ≤ z := by
  simpa only [Behavior.comp_apply] using (s.consumer f).aConstructor_iff g z

end BoundedShape
end Hstar.TypeConstruction
