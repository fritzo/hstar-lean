module

public import Hstar.JoinDegreeCalculus
public import Hstar.TypeClosure
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite selections that preserve every closed upper bound

An indexed family has a small subfamily with the same upper bounds among
the fixed points of c. This condition is stronger than a degree bound
because the selection works for every downstream observation at once.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

/-- A bound on the number of original indices needed, even for infinite families. -/
def SelectionBound (k : Nat) (c : Behavior) : Prop :=
  ∀ ⦃ι : Type⦄ (v : ι → Behavior), ∃ s : Finset ι, s.card ≤ k ∧
    ∀ y, app c y = y → (∀ i ∈ s, v i ≤ y) → ∀ i, v i ≤ y

namespace SelectionBound

variable {k l : Nat} {a b : Behavior}

theorem mono (h : SelectionBound k a) (hkl : k ≤ l) : SelectionBound l a := by
  intro ι v
  obtain ⟨s, hs, he⟩ := h v
  exact ⟨s, hs.trans hkl, he⟩

theorem refine (h : SelectionBound k a) (hab : ∀ y, app b y = y → app a y = y) :
    SelectionBound k b := by
  intro ι v
  obtain ⟨s, hs, he⟩ := h v
  exact ⟨s, hs, fun y hy => he y (hab y hy)⟩

/-- For a closure it suffices to consider already closed inputs. -/
theorem of_fixed (ha : IsClosure a)
    (h : ∀ ⦃ι : Type⦄ (v : ι → Behavior), (∀ i, app a (v i) = v i) →
      ∃ s : Finset ι, s.card ≤ k ∧
        ∀ y, app a y = y → (∀ i ∈ s, v i ≤ y) → ∀ i, v i ≤ y) :
    SelectionBound k a := by
  intro ι v
  obtain ⟨s, hs, he⟩ := h (fun i => app a (v i)) (fun i => ha.idempotent _)
  refine ⟨s, hs, fun y hy hl i => (ha.extensive _).trans (he y hy ?_ i)⟩
  exact fun j hj => (app_mono le_rfl (hl j hj)).trans_eq hy

/-- A complete trace cover compresses to one exact input for the cast. -/
theorem cover (h : SelectionBound k a) (ha : IsClosure a) {ι : Type} (v : ι → Behavior)
    (x : Behavior) (hc : ∀ args, args ∈ x.traces ↔ ∃ i, args ∈ (v i).traces) :
    ∃ s : Finset ι, s.card ≤ k ∧ app a x = app a (s.sup v) := by
  obtain ⟨s, hs, he⟩ := h v
  refine ⟨s, hs, le_antisymm ?_ (app_mono le_rfl (Finset.sup_le fun i _ =>
    (traces_le_iff _ _).mp fun args ho => (hc args).mpr ⟨i, ho⟩))⟩
  have hl := he _ (ha.idempotent (s.sup v)) fun i hi =>
    (Finset.le_sup hi).trans (ha.extensive _)
  refine (app_mono le_rfl ?_).trans_eq (ha.idempotent _)
  apply (traces_le_iff _ _).mp
  intro args ho
  obtain ⟨i, hi⟩ := (hc args).mp ho
  exact (traces_le_iff _ _).mpr (hl i) hi

theorem aConstructor (h : SelectionBound k a) (ha : IsClosure a) (g : Behavior) :
    ∃ s : Finset JoinDegree.Instance, s.card ≤ k ∧
      app a (app Behavior.aConstructor g) = app a (s.sup (JoinDegree.callback g)) :=
  h.cover ha _ _ (JoinDegree.callback_cover g)

theorem degree (h : SelectionBound k a) (ha : IsClosure a) (g : Behavior) :
    JoinDegree k (Algebra.comp g a) := by
  classical
  intro s z hn
  obtain ⟨t, ht, he⟩ := h (fun i : ↥s => i.val)
  let u := t.image Subtype.val
  have hu : u ⊆ s := Finset.image_subset_iff.mpr (fun j _ => j.property)
  have hl : s.sup id ≤ app a (u.sup id) := by
    apply Finset.sup_le
    intro i hi
    refine he _ (ha.idempotent (u.sup id)) (fun j hj => ?_) ⟨i, hi⟩
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hj)).trans (ha.extensive _)
  refine ⟨u, hu, Finset.card_image_le.trans ht, fun hb => hn ?_⟩
  rw [Behavior.comp_apply] at hb ⊢
  exact (app_mono le_rfl ((app_mono le_rfl hl).trans_eq (ha.idempotent _))).trans hb

/-- Each domain value may select a different set of input functions.
Taking their union retains one family valid at every argument. -/
theorem arrow (h : SelectionBound k b) (ha : IsClosure a) (hb : IsClosure b)
    (xs : Finset Behavior) (hx : ∀ x, app a x ∈ xs) :
    SelectionBound (xs.card * k) (TypeConstruction.arrow a b) := by
  classical
  intro ι v
  choose s hs he using fun x : Behavior => h (fun i => app (v i) x)
  refine ⟨xs.biUnion s, Finset.card_biUnion_le_card_mul xs s k (fun x _ => hs x), ?_⟩
  intro y hy hl i
  apply le_of_app_le
  intro x
  have hh := congrArg (fun f => app f x) hy
  rw [arrow_apply] at hh
  refine (app_mono le_rfl (ha.extensive x)).trans (he (app a x) _ ?_ ?_ i)
  · exact (congrArg (app b) hh.symm).trans ((hb.idempotent _).trans hh)
  · intro j hj
    exact (app_mono (hl j (Finset.mem_biUnion.mpr ⟨_, hx x, hj⟩)) le_rfl).trans
      ((hb.extensive _).trans_eq hh)

end SelectionBound
end Hstar.TypeConstruction
