module

public import Hstar.Oracle.SemisetConsumer

/-! # Learning a name from increasing comparison evidence -/

@[expose] public noncomputable section

namespace Hstar

/-- A finite set of premises is available at one common stage. -/
theorem finite_stage {α : Type} {R : Nat → Set α} (h : Monotone R) (F : Finset α)
    (hf : ∀ p ∈ F, ∃ n, p ∈ R n) : ∃ n, ∀ p ∈ F, p ∈ R n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨i, hi⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    refine ⟨max i j, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h (le_max_left _ _) hi
    · exact h (le_max_right _ _) (hj p hp)

open Observation

theorem QLess.meaning_iUnion {R : Nat → QLess.Table} (h : Monotone R) (a : OTerm) :
    QLess.meaning (⋃ n, R n) a = ⨆ n, QLess.meaning (R n) a := by
  refine le_antisymm (iSup_le fun F => ?_)
    (iSup_le fun n => QLess.meaning_mono (Set.subset_iUnion R n) a)
  obtain ⟨n, hn⟩ := finite_stage h F.val fun _ hp => Set.mem_iUnion.mp (F.property hp)
  exact le_iSup_of_le n (le_iSup_of_le (⟨F.val, fun {p} hp => hn p hp⟩ : QLess.Sub (R n)) le_rfl)

namespace Semiset

open QLess (Table qlessTable)
open PlotkinFlat

variable {R : Table} {t : Term}

theorem neighbors_represents (h : R ⊆ qlessTable) (t : Term) :
    Represents (neighbors R t) (Algebra.denote t) := by
  refine ⟨⟨t, Or.inl rfl⟩, ?_⟩
  have hs := neighbors_mono h t
  rw [neighbors_final] at hs
  exact fun _ ht => hs ht

/-- Clients that respect contextual equality need no coverage assumption. -/
theorem consume_stage (h : R ⊆ qlessTable) (t : Term) {f : Completion} (hf : Extensional f) :
    Completion.app (QLess.meaning R (.app expand (.const (quote t)))) f =
      Completion.app (name (Algebra.denote t)) f := by
  rw [expand_spec]
  exact hf.partial_eq (neighbors_represents h t)

/-- Each comparison may arrive at a different stage. The seed needs neither. -/
def Covers (tables : Nat → Table) (t : Term) : Prop :=
  ∀ u, (Algebra.denote u : Behavior) = Algebra.denote t → u ≠ t →
    (∃ n, (t, Term.app .k u) ∈ tables n) ∧ (∃ n, (u, Term.app .k t) ∈ tables n)

theorem expand_limit_iff {tables : Nat → Table} (hm : Monotone tables)
    (hs : ∀ n, tables n ⊆ qlessTable) (t : Term) :
    (⨆ n, QLess.meaning (tables n) (.app expand (.const (quote t)))) =
      name (Algebra.denote t) ↔ Covers tables t := by
  rw [← QLess.meaning_iUnion hm, expand_spec, name, le_antisymm_iff, pack_le_iff, pack_le_iff]
  have h := neighbors_represents (Set.iUnion_subset hs) t
  refine (and_iff_right (show neighbors (⋃ n, tables n) t ⊆ _ from fun _ hu => h.2 _ hu)).trans ?_
  constructor
  · intro e u hu hn
    obtain ⟨ha, hb⟩ := (e hu).resolve_left hn
    exact ⟨Set.mem_iUnion.mp ha, Set.mem_iUnion.mp hb⟩
  · intro c u hu
    by_cases he : u = t
    · exact Or.inl he
    obtain ⟨ha, hb⟩ := c u hu he
    exact Or.inr ⟨Set.mem_iUnion.mpr ha, Set.mem_iUnion.mpr hb⟩

theorem expand_limit {tables : Nat → Table} (hm : Monotone tables)
    (hc : (⋃ n, tables n) = qlessTable) (t : Term) :
    (⨆ n, QLess.meaning (tables n) (.app expand (.const (quote t)))) =
      name (Algebra.denote t) := by
  rw [← QLess.meaning_iUnion hm, hc, expand_name]

end Semiset
end Hstar
