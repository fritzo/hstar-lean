module

public import Hstar.JoinDegreeCalculus
public import Hstar.TypeClosure
import Mathlib.Data.Fintype.EquivFin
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

/-- Selection for a specified index type. Constructor rules keep this
index type unchanged, even when they project several fields. -/
def SelectionAt (ι : Type) (k : Nat) (c : Behavior) : Prop :=
  ∀ (v : ι → Behavior), ∃ s : Finset ι, s.card ≤ k ∧
    ∀ y, app c y = y → (∀ i ∈ s, v i ≤ y) → ∀ i, v i ≤ y

namespace SelectionAt

variable {ι : Type} {k : Nat} {a b : Behavior}

/-- For a closure it suffices to consider already closed inputs. -/
theorem of_fixed (ha : IsClosure a)
    (h : ∀ (v : ι → Behavior), (∀ i, app a (v i) = v i) →
      ∃ s : Finset ι, s.card ≤ k ∧
        ∀ y, app a y = y → (∀ i ∈ s, v i ≤ y) → ∀ i, v i ≤ y) :
    SelectionAt ι k a := by
  intro v
  obtain ⟨s, hs, he⟩ := h (fun i => app a (v i)) (fun i => ha.idempotent _)
  refine ⟨s, hs, fun y hy hl i => (ha.extensive _).trans (he y hy ?_ i)⟩
  exact fun j hj => (app_mono le_rfl (hl j hj)).trans_eq hy

/-- Each domain value may select a different set of input functions.
Taking their union retains one family valid at every argument. -/
theorem arrow (h : SelectionAt ι k b) (ha : IsClosure a) (hb : IsClosure b)
    (xs : Finset Behavior) (hx : ∀ x, app a x ∈ xs) :
    SelectionAt ι (xs.card * k) (TypeConstruction.arrow a b) := by
  classical
  intro v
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

end SelectionAt

/-- A bound on the number of original indices needed, even for infinite families. -/
def SelectionBound (k : Nat) (c : Behavior) : Prop :=
  ∀ ⦃ι : Type⦄, SelectionAt ι k c

/-- One selection reproduces the exact cast result on each finite join. -/
def FiniteSelection (k : Nat) (a : Behavior) : Prop :=
  ∀ s : Finset Behavior, ∃ t ⊆ s, t.card ≤ k ∧ app a (s.sup id) = app a (t.sup id)

variable {k l : Nat} {a b : Behavior}

theorem SelectionAt.subset (ha : IsClosure a) {ι : Type} (s : Finset ι) (v : ι → Behavior)
    (h : SelectionAt ↥s k a) :
    ∃ t ⊆ s, t.card ≤ k ∧ app a (s.sup v) = app a (t.sup v) := by
  classical
  obtain ⟨t, ht, he⟩ := h (fun i => v i)
  let u := t.image Subtype.val
  have hu : u ⊆ s := Finset.image_subset_iff.mpr (fun j _ => j.property)
  have hl : s.sup v ≤ app a (u.sup v) := by
    apply Finset.sup_le
    intro i hi
    refine he _ (ha.idempotent (u.sup v)) (fun j hj => ?_) ⟨i, hi⟩
    exact (Finset.le_sup (f := v) (Finset.mem_image_of_mem Subtype.val hj)).trans (ha.extensive _)
  exact ⟨u, hu, Finset.card_image_le.trans ht, le_antisymm
    ((app_mono le_rfl hl).trans_eq (ha.idempotent _)) (app_mono le_rfl (Finset.sup_mono hu))⟩

namespace FiniteSelection

theorem indexed (h : FiniteSelection k a) (ha : IsClosure a) (ι : Type) [Finite ι] :
    SelectionAt ι k a := by
  classical
  let := Fintype.ofFinite ι
  intro v
  obtain ⟨t, ht, hc, he⟩ := h (Finset.univ.image v)
  have hp (x : ↥t) : ∃ i, v i = x := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ht x.property)
    exact ⟨i, hi⟩
  choose f hf using hp
  refine ⟨t.attach.image f, Finset.card_image_le.trans (by simpa using hc), ?_⟩
  intro y hy hl i
  have hu : t.sup id ≤ y := by
    refine Finset.sup_le fun x hx => ?_
    exact (hf ⟨x, hx⟩).ge.trans (hl _ (Finset.mem_image_of_mem _ (t.mem_attach ⟨x, hx⟩)))
  have hi : v i ≤ (Finset.univ.image v).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact hi.trans ((ha.extensive _).trans (he.le.trans ((app_mono le_rfl hu).trans_eq hy)))

theorem of_indexed (ha : IsClosure a)
    (h : ∀ (ι : Type) [Finite ι], SelectionAt ι k a) : FiniteSelection k a :=
  fun s => SelectionAt.subset ha s id (h _)

theorem subset (h : FiniteSelection k a) (ha : IsClosure a) {ι : Type} (s : Finset ι) (v : ι → Behavior) :
    ∃ t ⊆ s, t.card ≤ k ∧ app a (s.sup v) = app a (t.sup v) :=
  SelectionAt.subset ha s v (h.indexed ha _)

theorem mono (h : FiniteSelection k a) (hl : k ≤ l) : FiniteSelection l a := by
  intro s
  obtain ⟨t, ht, hc, he⟩ := h s
  exact ⟨t, ht, hc.trans hl, he⟩

theorem degree (h : FiniteSelection k a) (g : Behavior) : JoinDegree k (Algebra.comp g a) := by
  intro s z hn
  obtain ⟨t, ht, hc, he⟩ := h s
  refine ⟨t, ht, hc, ?_⟩
  rwa [Behavior.comp_apply, he, ← Behavior.comp_apply] at hn

end FiniteSelection

theorem SelectionBound.finite (h : SelectionBound k a) (ha : IsClosure a) : FiniteSelection k a :=
  FiniteSelection.of_indexed ha fun ι _ => @h ι

namespace SelectionBound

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
    SelectionBound k a := fun {ι} => SelectionAt.of_fixed ha (@h ι)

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
    JoinDegree k (Algebra.comp g a) := (h.finite ha).degree g

/-- Each domain value may select a different set of input functions.
Taking their union retains one family valid at every argument. -/
theorem arrow (h : SelectionBound k b) (ha : IsClosure a) (hb : IsClosure b)
    (xs : Finset Behavior) (hx : ∀ x, app a x ∈ xs) :
    SelectionBound (xs.card * k) (TypeConstruction.arrow a b) :=
  fun {ι} => SelectionAt.arrow (@h ι) ha hb xs hx

end SelectionBound
end Hstar.TypeConstruction
