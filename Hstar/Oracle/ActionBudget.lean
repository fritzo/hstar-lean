module

public import Hstar.Oracle.RegularAction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Hstar.Oracle.ActionLibrary
import Hstar.Oracle.ActionWidth

/-! # Quadratic shared syntax for every multiplication equation -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local notation "C" => Term.c
local notation "B" => Term.b
variable {m n l : ℕ}

theorem pack_bound {ι : Type*} (lib : Finset Term) (is : Finset ι)
    (t : ι → Term) (b : ℕ) (h : ∀ i, overhead lib (t i) ≤ b) :
    (is.biUnion (fun i => parts (t i)) \ lib).card ≤ is.card * b := by
  have s : is.biUnion (fun i => parts (t i)) \ lib ⊆
      is.biUnion (fun i => parts (t i) \ lib) := by
    intro x k
    obtain ⟨l,r⟩ := Finset.mem_sdiff.mp k
    obtain ⟨i,y,z⟩ := Finset.mem_biUnion.mp l
    exact Finset.mem_biUnion.mpr ⟨i,y,Finset.mem_sdiff.mpr ⟨z,r⟩⟩
  exact (Finset.card_le_card s).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => h i))

theorem union_width (x y lib : Finset Term) :
    ((x ∪ y) \ lib).card ≤ (x \ lib).card + (y \ lib).card := by
  rw [Finset.union_sdiff_distrib]
  exact Finset.card_union_le ..

theorem library_cost (m : ℕ) :
    (library m \ base).card ≤ 1 + 2 * m + m * (5 * m + 2) := by
  have b := app_cost base C B
  rw [free hasC,free hasB] at b
  have z := pack_bound base Finset.univ (column (m := m)) _ column_cost
  rw [Finset.card_univ,Fintype.card_fin] at z
  refine (union_width ..).trans (Nat.add_le_add ?_ z)
  refine (union_width ..).trans (Nat.add_le_add ?_ (constant_cost _))
  rw [Finset.union_sdiff_left]
  exact b

variable {M : Type*} [Monoid M]

def allActions (e : Fin n ≃ M) := library n ∪
    Finset.univ.biUnion (fun i => parts (act e (e i)))

theorem total (e : Fin n ≃ M) :
    (allActions e \ base).card ≤ 1 + 2 * n + n * (5 * n + 2) + n * (2 * n + 1) := by
  have z := pack_bound (library n) Finset.univ (fun i => act e (e i)) (2 * n + 1)
    (fun i => select_cost (shift e (e i)))
  rw [Finset.card_univ,Fintype.card_fin] at z
  rw [allActions,Finset.union_comm,← Finset.sdiff_union_self_eq_union]
  refine (union_width ..).trans ?_
  rw [Nat.add_comm]
  exact Nat.add_le_add (library_cost n) ((Finset.card_le_card Finset.sdiff_subset).trans z)

theorem contains (e : Fin n ≃ M) (a : M) : parts (act e a) ⊆ allActions e := by
  intro t h
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨e.symm a,Finset.mem_univ _,by rwa [Equiv.apply_symm_apply]⟩

end Hstar.Observation.Completion.Reflection.Work.Action
