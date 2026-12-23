module

public import Hstar.ProbeTable

/-! # Irreducible families of explanations in the positive probe topology -/

@[expose] public section

namespace Hstar.Observation.Positive

open Behavior (lhsAccepts)
open Completion (Fits answers)

/-- All behaviors introducing no success outside the table. -/
def witnesses (T : Set Term) : Set Behavior := {x | Fits T x}

/-- All successes observed anywhere in a family. -/
def table (W : Set Behavior) : Set Term := {p | ∃ x ∈ W, lhsAccepts p x}

/-- A globally compatible explanation for each finite experiment. -/
def Explained (T : Set Term) : Prop :=
  ∀ s : Finset Term, ∃ x, Fits T x ∧ ∀ p ∈ s, lhsAccepts p x ↔ p ∈ T

def success (p : Term) : Set Behavior := {x | lhsAccepts p x}

scoped instance : TopologicalSpace Behavior :=
  TopologicalSpace.generateFrom (Set.range success)

theorem isOpen_success (p : Term) : IsOpen (success p) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨p, rfl⟩

theorem isClosed_witnesses (T : Set Term) : IsClosed (witnesses T) := by
  have he : witnesses T = ⋂ p ∈ Tᶜ, (success p)ᶜ := by
    ext x
    simp only [witnesses, Fits, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      success]
    exact forall_congr' fun p => not_imp_not.symm
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => (isOpen_success p).isClosed_compl

/-- A neighborhood contains a finite conjunction of successful probes. -/
theorem finite_basis {u : Set Behavior} (hu : IsOpen u) {x : Behavior} (hx : x ∈ u) :
    ∃ s : Finset Term, (∀ p ∈ s, lhsAccepts p x) ∧
      ∀ y, (∀ p ∈ s, lhsAccepts p y) → y ∈ u := by
  change TopologicalSpace.GenerateOpen (Set.range success) u at hu
  induction hu with
  | basic u h =>
    obtain ⟨p, rfl⟩ := h
    exact ⟨{p}, by simpa using (show lhsAccepts p x from hx), fun y h => h p (by simp)⟩
  | univ => exact ⟨∅, by simp, fun _ _ => Set.mem_univ _⟩
  | inter _ _ _ _ ih jh =>
    obtain ⟨s, hs, h⟩ := ih hx.1
    obtain ⟨t, ht, k⟩ := jh hx.2
    refine ⟨s ∪ t, fun p hp => (Finset.mem_union.mp hp).elim (hs p) (ht p), fun y hy => ?_⟩
    exact ⟨h y fun p hp => hy p (Finset.mem_union_left _ hp),
      k y fun p hp => hy p (Finset.mem_union_right _ hp)⟩
  | sUnion _ _ ih =>
    obtain ⟨v, hv, hxv⟩ := Set.mem_sUnion.mp hx
    obtain ⟨s, hs, h⟩ := ih v hv hxv
    exact ⟨s, hs, fun y hy => Set.mem_sUnion.mpr ⟨v, hv, h y hy⟩⟩

theorem Explained.irreducible {T : Set Term} (h : Explained T) :
    IsIrreducible (witnesses T) := by
  obtain ⟨x, hx, _⟩ := h ∅
  refine ⟨⟨x, hx⟩, ?_⟩
  rintro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  obtain ⟨s, hs, hsu⟩ := finite_basis hu hau
  obtain ⟨t, ht, htv⟩ := finite_basis hv hbv
  obtain ⟨y, hy, he⟩ := h (s ∪ t)
  exact ⟨y, hy, hsu y fun p hp => (he p (Finset.mem_union_left _ hp)).mpr (ha p (hs p hp)),
    htv y fun p hp => (he p (Finset.mem_union_right _ hp)).mpr (hb p (ht p hp))⟩

theorem Explained.table_witnesses {T : Set Term} (h : Explained T) :
    table (witnesses T) = T := by
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    exact hx p hp
  · obtain ⟨x, hx, ha⟩ := h {p}
    exact fun hp => ⟨x, hx, (ha p (by simp)).mpr hp⟩

private theorem isOpen_batch (s : Finset Term) (T : Set Term) :
    IsOpen {x : Behavior | ∀ p ∈ s, p ∈ T → lhsAccepts p x} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun p _ => isOpen_iInter_of_finite fun _ => isOpen_success p

private theorem batch {W : Set Behavior} (h : IsIrreducible W) (s : Finset Term) :
    ∃ x ∈ W, ∀ p ∈ s, p ∈ table W → lhsAccepts p x := by
    induction s using Finset.induction_on with
    | empty => simpa [Set.Nonempty] using h.1
    | @insert p s _ ih =>
      obtain ⟨x, hx, hs⟩ := ih
      by_cases hp : p ∈ table W
      · obtain ⟨y, hy, ha⟩ := hp
        obtain ⟨z, hz, he, hf⟩ := h.2 _ _ (isOpen_batch s (table W)) (isOpen_success p)
          ⟨x, hx, hs⟩ ⟨y, hy, ha⟩
        exact ⟨z, hz, fun q hq hmem => (Finset.mem_insert.mp hq).elim
          (fun e => e.symm ▸ (show lhsAccepts p z from hf)) (fun a => he q a hmem)⟩
      · refine ⟨x, hx, fun q hq hmem => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | a
        · exact (hp hmem).elim
        · exact hs q a hmem

theorem explained_table {W : Set Behavior} (h : IsIrreducible W) :
    Explained (table W) := by
  intro s
  obtain ⟨x, hx, hs⟩ := batch h s
  exact ⟨x, fun _ hp => ⟨x, hx, hp⟩, fun p hp => ⟨fun ha => ⟨x, hx, ha⟩, hs p hp⟩⟩

theorem witnesses_table {W : Set Behavior} (h : IsIrreducible W) (hc : IsClosed W) :
    witnesses (table W) = W := by
  ext x
  refine ⟨fun hx => ?_, fun hx p hp => ⟨x, hx, hp⟩⟩
  by_contra hn
  obtain ⟨s, hs, hu⟩ := finite_basis hc.isOpen_compl (Set.mem_compl hn)
  obtain ⟨y, hy, he⟩ := batch h s
  exact hu y (fun p hp => he p hp (hx p (hs p hp))) hy

/-- The points of the sobrification, presented by their positive answers. -/
def explainedEquiv : {T : Set Term // Explained T} ≃
    {W : Set Behavior // IsIrreducible W ∧ IsClosed W} where
  toFun T := ⟨witnesses T.val, T.property.irreducible, isClosed_witnesses _⟩
  invFun W := ⟨table W.val, explained_table W.property.1⟩
  left_inv T := Subtype.ext T.property.table_witnesses
  right_inv W := Subtype.ext (witnesses_table W.property.1 W.property.2)

theorem Explained.realizable_iff {T : Set Term} (h : Explained T) :
    (∃ X, answers X = T) ↔ DirectedOn (· ≤ ·) (witnesses T) := by
  rw [Completion.exists_answers_iff]
  constructor
  · exact fun a x hx y hy => ⟨_, a.2 x y hx hy, le_sup_left, le_sup_right⟩
  · intro hd
    refine ⟨h, fun x y hx hy => ?_⟩
    obtain ⟨z, hz, h1, h2⟩ := hd x hx y hy
    exact fun p hp => hz p (Behavior.lhsAccepts_mono p (sup_le h1 h2) hp)

theorem realizable_table_iff {W : Set Behavior} (h : IsIrreducible W) (hc : IsClosed W) :
    (∃ X, answers X = table W) ↔ DirectedOn (· ≤ ·) W := by
  rw [(explained_table h).realizable_iff, witnesses_table h hc]

end Hstar.Observation.Positive
