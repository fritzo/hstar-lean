module

public import Hstar.Hereditary.Codes
import Hstar.Hereditary.SplitTags
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Principal partitions for a fixed arrow shape

Give the leaves distinct indices for unrestricted inference, or repeat an
index to require sharing. An accepted labeling has a finest refinement,
unique up to the names and unused labels of its classes.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

variable {n k l : Nat} (t : ProbeType (Fin n)) (x : Behavior)

/-- Membership at the relabeled type. -/
def Accepts (p : Fin n → Fin k) : Prop := app (prenexRaw (mapAtoms p t)) x = x

variable {t x}

/-- Identifying more labels preserves membership. -/
theorem Accepts.coarsen {p : Fin n → Fin k} (hp : Accepts t x p) (q : Fin n → Fin l)
    (h : ∀ i j, p i = p j → q i = q j) : Accepts t x q := by
  classical
  let f (a : Fin k) := if ha : ∃ i, p i = a then q ha.choose else q t.resultAtom
  have he : (fun i => f (p i)) = q := by
    funext i
    have hi : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [f, dite_eq_left hi]
    exact h _ _ hi.choose_spec
  have hl := prenexRaw_coarsen f (mapAtoms p t)
  rw [mapAtoms_mapAtoms, he] at hl
  exact ((app_mono hl le_rfl).trans_eq hp).antisymm (prenexRaw_extensive _ _)

/-- Pairing labels computes the common refinement. -/
theorem accepts_pair_iff (t : ProbeType (Fin n)) (x : Behavior)
    (p : Fin n → Fin k) (q : Fin n → Fin l) :
    Accepts t x (fun i => finProdFinEquiv (p i, q i)) ↔ Accepts t x p ∧ Accepts t x q := by
  let e : Fin (k * l) ≃ Fin k × Fin l := finProdFinEquiv.symm
  have h := prenexRaw_split_fixed (fun a => (e a).1) (fun a => (e a).2)
    (fun _ _ h₁ h₂ => e.injective (Prod.ext h₁ h₂))
    (mapAtoms (fun i => finProdFinEquiv (p i, q i)) t) x
  simpa only [Accepts, mapAtoms_mapAtoms, e, Equiv.symm_apply_apply] using h

private theorem refineOn {a : Fin n → Fin k} (ha : Accepts t x a)
    (s : Finset (Fin n × Fin n)) :
    ∃ m, ∃ p : Fin n → Fin m, Accepts t x p ∧
      ∀ ij ∈ s, p ij.1 = p ij.2 → ∀ l (q : Fin n → Fin l), Accepts t x q → q ij.1 = q ij.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, a, ha, by simp⟩
  | @insert ij s _ ih =>
    obtain ⟨m, p, hp, hs⟩ := ih
    by_cases h : ∀ l (q : Fin n → Fin l), Accepts t x q → q ij.1 = q ij.2
    · refine ⟨_, p, hp, ?_⟩
      intro uv huv he
      rcases Finset.mem_insert.mp huv with rfl | hv
      · exact h
      · exact hs uv hv he
    · push Not at h
      obtain ⟨l, q, hq, hn⟩ := h
      refine ⟨_, _, (accepts_pair_iff t x p q).mpr ⟨hp, hq⟩, ?_⟩
      intro uv huv he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
      rcases Finset.mem_insert.mp huv with rfl | hv
      · exact (hn h₂).elim
      · exact hs uv hv h₁

/-- Every inhabited shape admits a principal partition. Its coarsenings
are exactly the accepted labelings, over any finite alphabet. -/
theorem exists_principal_partition {a : Fin n → Fin k} (ha : Accepts t x a) :
    ∃ m, ∃ p : Fin n → Fin m, Accepts t x p ∧
      ∀ l (q : Fin n → Fin l), Accepts t x q ↔ ∀ i j, p i = p j → q i = q j := by
  obtain ⟨m, p, hp, hs⟩ := refineOn ha Finset.univ
  exact ⟨m, p, hp, fun l q => ⟨fun h i j he => hs (i, j) (Finset.mem_univ _) he l q h,
    hp.coarsen q⟩⟩

/-- Independent checks along any separating family of coordinates suffice.
A base labeling handles the empty family, including the one-atom case. -/
theorem accepts_iff_coordinates {a : Fin n → Fin k} (ha : Accepts t x a)
    {ι : Type} (bits : ι → Fin n → Fin 2)
    (sep : ∀ i j, (∀ b, bits b i = bits b j) → i = j) :
    app (prenexRaw t) x = x ↔ ∀ b, Accepts t x (bits b) := by
  constructor
  · intro h b
    exact ((app_mono (prenexRaw_coarsen (bits b) t) le_rfl).trans_eq h).antisymm
      (prenexRaw_extensive _ _)
  · intro h
    obtain ⟨m, p, _, hp⟩ := exists_principal_partition ha
    have he := (hp n id).mpr fun i j hij => sep i j fun b => (hp 2 _).mp (h b) i j hij
    have hid : mapAtoms id t = t := by
      clear * - t
      induction t with
      | atom => rfl
      | arrow u v hu hv => simp only [mapAtoms, hu, hv]
    unfold Accepts at he
    rwa [hid] at he

/-- Reconstruct the principal equivalence relation from the accepted binary cuts. -/
def sameClass (cuts : List (Fin n → Fin 2)) (i j : Fin n) : Bool :=
  cuts.all fun b => b i == b j

/-- A finite table of binary decisions can answer queries at any alphabet size.
The empty list means even the one-atom shape failed. -/
def checkLabels (cuts : List (Fin n → Fin 2)) (q : Fin n → Fin l) : Bool :=
  !cuts.isEmpty && decide (∀ i j, sameClass cuts i j = true → q i = q j)

/-- Any nonempty collection of certified positive cuts can prove new memberships. -/
theorem checkLabels_sound {cuts : List (Fin n → Fin 2)}
    (hc : ∀ b ∈ cuts, Accepts t x b) (q : Fin n → Fin l) :
    checkLabels cuts q = true → Accepts t x q := by
  simp only [checkLabels, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_eq_false_iff, sameClass, List.all_eq_true, beq_iff_eq]
  rintro ⟨hn, h⟩
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨m, p, _, hp⟩ := exists_principal_partition (hc b hb)
  exact (hp l q).mpr fun i j he => h i j fun c hmem => (hp 2 c).mp (hc c hmem) i j he

theorem checkLabels_iff {cuts : List (Fin n → Fin 2)}
    (hc : ∀ b, b ∈ cuts ↔ Accepts t x b) (q : Fin n → Fin l) :
    checkLabels cuts q = true ↔ Accepts t x q := by
  refine ⟨checkLabels_sound (fun b => (hc b).mp) q, ?_⟩
  simp only [checkLabels, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.isEmpty_eq_false_iff, sameClass, List.all_eq_true, beq_iff_eq]
  intro h
  have bit (i : Fin n) : (fun j => if q i = q j then (0 : Fin 2) else 1) ∈ cuts :=
    (hc _).mpr (h.coarsen _ fun u v huv => by simp only [huv])
  refine ⟨List.ne_nil_of_mem (bit t.resultAtom), ?_⟩
  intro i j he
  by_contra hn
  have hh := he _ (bit i)
  simp [hn] at hh

end Hstar.Hereditary
