module

public import Hstar.Pomagma.CompletedBoundedIntersection
public import Mathlib.Data.Finset.Prod
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedTypes
public import Mathlib.Data.Set.Finite.Basic
public import Hstar.Pomagma.CompletedFiniteClosure

/-! # Finite order tests and height bounds for closures above a common base -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Completion

local notation "P" => embed (Algebra.denote Term.intersection)
local notation "TOP" => embed (Top.top : Behavior)

theorem comp_le_iff_range (c f g : Completion) :
    comp f c ≤ comp g c ↔ ∀ x ∈ Set.range (app c), app f x ≤ app g x := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    simpa only [Completion.comp_apply] using app_mono h (le_refl x)
  · intro h
    apply le_of_app_le
    intro x
    rw [Completion.comp_apply, Completion.comp_apply]
    exact h _ ⟨x, rfl⟩

/-- It suffices to list all non-TOP outputs of the base closure. -/
def fixedTable (ys : Finset Completion) (a : Completion) : Finset Completion := by
  classical
  exact ys.filter fun x => app a x = x

theorem fixedTable_order {c a b : Completion} (hc : isClosure c)
    (ha : isClosure a) (hb : isClosure b) (hcb : c ≤ b)
    (ys : Finset Completion) (hr : ∀ x, app c x = TOP ∨ app c x ∈ ys) :
    a ≤ b ↔ fixedTable ys b ⊆ fixedTable ys a := by
  classical
  simp only [fixedTable, Finset.subset_iff, Finset.mem_filter]
  constructor
  · rintro h x ⟨hx, he⟩
    exact ⟨hx, le_antisymm ((app_mono h le_rfl).trans_eq he) (extensive ha _)⟩
  · intro h
    apply le_of_app_le
    intro x
    have he : app c (app b x) = app b x := by
      rw [← Completion.comp_apply, absorb_right hb hc hcb]
    refine (app_mono le_rfl (extensive hb x)).trans ?_
    rcases (show app b x = TOP ∨ app b x ∈ ys by simpa only [he] using hr (app b x)) with ht | hy
    · rw [ht]
      exact le_embed_top _
    exact (h ⟨hy, idempotent hb _⟩).2.le

private theorem above {c a : Completion} (hc : finiteClosure c) (ha : a ∈ Set.range (app (app P c))) :
    c ≤ a ∧ isClosure a := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨by rw [intersection_apply]; exact le_sup_left.trans (below_V _),
    (finiteClosure_intersection hc x).1⟩

theorem curried_card {c : Completion} (hc : finiteClosure c)
    (ys : Finset Completion) (hr : ∀ x, app c x = TOP ∨ app c x ∈ ys) :
    (finiteClosure_intersection_curried hc).2.toFinset.card ≤ 2 ^ ys.card := by
  classical
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fixedTable ys)
  · intro a _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  intro a ha b hb he
  obtain ⟨hca, ha'⟩ := above hc ((finiteClosure_intersection_curried hc).2.mem_toFinset.mp ha)
  obtain ⟨hcb, hb'⟩ := above hc ((finiteClosure_intersection_curried hc).2.mem_toFinset.mp hb)
  exact le_antisymm ((fixedTable_order hc.1 ha' hb' hcb ys hr).mpr he.ge)
    ((fixedTable_order hc.1 hb' ha' hca ys hr).mpr he.le)

/-- Each strict increase must remove a test from the finite table. -/
theorem intersection_of_table {c : Completion} (hc : isClosure c) (f : Completion)
    {α : Type} (tests : Finset α) (table : Completion → Finset α)
    (sub : ∀ a, table a ⊆ tests)
    (order : ∀ a ∈ Set.range (app c), ∀ b ∈ Set.range (app c), a ≤ b ↔ table b ⊆ table a) :
    app (app P c) f = rounds c f tests.card := by
  apply intersection_of_height hc
  intro y hy hlt
  have dec (i : Nat) (hi : i ≤ tests.card) :
      (table (y (i + 1))).card < (table (y i)).card :=
    Finset.card_lt_card ⟨(order _ (hy i) _ (hy (i + 1))).mp (hlt i hi).le,
      fun h => (hlt i hi).not_ge ((order _ (hy (i + 1)) _ (hy i)).mpr h)⟩
  have bound (i : Nat) (hi : i ≤ tests.card + 1) :
      (table (y i)).card + i ≤ tests.card := by
    induction i with
    | zero => exact Finset.card_le_card (sub _)
    | succ i ih =>
      have := dec i (by omega)
      specialize ih (by omega)
      omega
  have := bound (tests.card + 1) le_rfl
  omega

/-- At most one round per non-TOP base output, despite the exponential
cardinality bound on the space of closures. -/
theorem curried_intersection_rounds {c : Completion} (hc : finiteClosure c)
    (ys : Finset Completion) (hr : ∀ x, app c x = TOP ∨ app c x ∈ ys) (f : Completion) :
    app (app P (app P c)) f = rounds (app P c) f ys.card := by
  classical
  apply intersection_of_table (finiteClosure_intersection_curried hc).1 f ys (fixedTable ys)
    (fun _ => Finset.filter_subset _ _)
  intro a ha b hb
  exact fixedTable_order hc.1 (above hc ha).2 (above hc hb).2 (above hc hb).1 ys hr

local notation "R" => embed (Algebra.denote Term.typeArrow)

/-- An arrow output is determined by its comparisons at base inputs
against all non-TOP result values. -/
theorem arrow_table_order {a b u v : Completion} (ha : isClosure a)
    (hu : u ∈ Set.range (app (app (app R a) b)))
    (hv : v ∈ Set.range (app (app (app R a) b)))
    (xs ys : Finset Completion) (hx : ∀ x, app a x ∈ xs)
    (hy : ∀ x, app b x = TOP ∨ app b x ∈ ys) :
    u ≤ v ↔ ∀ p ∈ (xs ×ˢ ys), app v p.1 ≤ p.2 → app u p.1 ≤ p.2 := by
  constructor
  · exact fun h _ _ he => (app_mono h le_rfl).trans he
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨g, rfl⟩ := hv
  intro h
  apply le_of_app_le
  intro x
  rw [arrow_apply, arrow_apply]
  rcases hy (app g (app a x)) with ht | ht
  · rw [ht]
    exact le_embed_top _
  have he := h (app a x, app b (app g (app a x))) (Finset.mem_product.mpr ⟨hx x, ht⟩)
  simp only [arrow_apply, idempotent ha] at he
  exact he le_rfl

theorem arrow_intersection_rounds {a b : Completion} (ha : isClosure a) (hb : isClosure b)
    (xs ys : Finset Completion) (hx : ∀ x, app a x ∈ xs)
    (hy : ∀ x, app b x = TOP ∨ app b x ∈ ys) (f : Completion) :
    app (app P (app (app R a) b)) f = rounds (app (app R a) b) f (xs.card * ys.card) := by
  classical
  rw [← Finset.card_product]
  apply intersection_of_table (arrow_closure ha hb) f (xs ×ˢ ys)
    (fun u => (xs ×ˢ ys).filter fun p => app u p.1 ≤ p.2) (fun _ => Finset.filter_subset _ _)
  intro u hu v hv
  rw [arrow_table_order ha hu hv xs ys hx hy]
  constructor
  · intro h p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, h p hp he⟩
  · intro h p hp he
    have hmem : p ∈ (xs ×ˢ ys).filter (fun q => app v q.1 ≤ q.2) :=
      Finset.mem_filter.mpr ⟨hp, he⟩
    exact (Finset.mem_filter.mp (h hmem)).2

end Hstar.Pomagma.Completed
