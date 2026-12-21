module

public import Hstar.SeparatedFamily
public import Hstar.TestableList
import Hstar.SelectionData

/-! # Exact selection costs of bounded and unbounded Scott lists -/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)

/-- Erase everything below the first n cons cells by closing the tail to TOP. -/
def listPrefix (a : Behavior) : Nat → Behavior
  | 0 => TOP
  | n + 1 => maybeType (prodType a (listPrefix a n))

theorem listPrefix_closure (a : Behavior) (n : Nat) : IsClosure (listPrefix a n) := by
  cases n with
  | zero =>
    exact isClosure_of_extensive_idempotent (fun _ => by rw [listPrefix, top_apply]; exact _root_.le_top)
      (fun _ => by rw [listPrefix, top_apply, top_apply])
  | succ => exact closure_intersection _ _

theorem listPrefix_fixed {a : Behavior} (ha : IsClosure a) (n : Nat) (y : Behavior)
    (hy : app (listPrefix a n) y = y) : app (listType a) y = y := by
  induction n generalizing y with
  | zero =>
    rw [listPrefix, top_apply] at hy
    exact (listType_fixed_iff _ _).mpr (.inl hy.symm)
  | succ n ih =>
    apply (listType_fixed_iff _ _).mpr
    rw [listPrefix] at hy
    rcases (maybeType_fixed_iff (closure_intersection _ _)).mp hy with h | h | h | ⟨p, h, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    refine .inr (.inr (.inr ⟨p, h, (prodType_fixed_iff ha (listType_isClosure _)).mpr ?_⟩))
    rcases (prodType_fixed_iff ha (listPrefix_closure a n)).mp hp with h' | ⟨u, v, he, hu, hv⟩
    · exact .inl h'
    · exact .inr ⟨u, v, he, hu, ih _ hv⟩

theorem listPrefix_apply_listType {a : Behavior} (ha : IsClosure a) (n : Nat) (x : Behavior) :
    app (listPrefix a n) (app (listType a) x) = app (listPrefix a n) x := by
  have hc := listPrefix_closure a n
  have hf := listPrefix_fixed ha n _ (hc.idempotent x)
  exact le_antisymm ((app_mono le_rfl ((app_mono le_rfl (hc.extensive x)).trans_eq hf)).trans_eq
    (hc.idempotent _)) (app_mono le_rfl ((listType_isClosure a).extensive x))

theorem SelectionBound.listPrefix {a : Behavior} {k : Nat} (h : SelectionBound k a)
    (ha : IsClosure a) (n : Nat) :
    SelectionBound (max 2 k * n) (TypeConstruction.listPrefix a n) := by
  induction n with
  | zero =>
    intro ι v
    refine ⟨∅, by simp, fun y hy _ _ => ?_⟩
    rw [TypeConstruction.listPrefix, top_apply] at hy
    exact _root_.le_top.trans_eq hy
  | succ n ih =>
    rw [TypeConstruction.listPrefix, Nat.mul_succ]
    exact ((h.prod ih ha (listPrefix_closure a n)).maybe (closure_intersection _ _)).mono (by omega)

theorem SeparatedFamily.listPrefix {a : Behavior} {k : Nat} (h : SeparatedFamily k a)
    (ha : IsClosure a) (n : Nat) : SeparatedFamily (k * n) (TypeConstruction.listPrefix a n) := by
  induction n with
  | zero => exact zero _
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, TypeConstruction.listPrefix]
    exact (h.prod ih ha (listPrefix_closure a n)).maybe (closure_intersection _ _)

theorem boolListPrefix_iff (n k : Nat) :
    SelectionBound k (listPrefix boolCast n) ↔ 2 * n ≤ k :=
  ⟨(SeparatedFamily.bool.listPrefix closure_boolCast n).lower,
    (SelectionBound.bool.listPrefix closure_boolCast n).mono⟩

theorem listType_no_selection {a : Behavior} {k : Nat} (h : SeparatedFamily k a)
    (ha : IsClosure a) (hk : 0 < k) (l : Nat) : ¬ SelectionBound l (listType a) := by
  intro hs
  have hl := (h.listPrefix ha (l + 1)).lower (hs.refine (listPrefix_fixed ha _))
  have := Nat.mul_le_mul_right (l + 1) hk
  omega

theorem listType_degree_of_prefix {a g : Behavior} {k : Nat} (h : SelectionBound k a)
    (ha : IsClosure a) (n : Nat) (hg : ∀ x, app g (app (listPrefix a n) x) = app g x) :
    JoinDegree (max 2 k * n) (Algebra.comp g (listType a)) := by
  have he : Algebra.comp g (listType a) = Algebra.comp g (listPrefix a n) := by
    apply Behavior.ext
    intro x
    rw [Behavior.comp_apply, Behavior.comp_apply, ← hg (app (listType a) x),
      listPrefix_apply_listType ha]
  rw [he]
  exact (h.listPrefix ha n).degree (listPrefix_closure a n) g

end Hstar.TypeConstruction
