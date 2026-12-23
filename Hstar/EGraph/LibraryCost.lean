module

public import Hstar.EGraph.Horn
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lower bounds on rule cost from deletion experiments

A library contains candidate Horn rules. The inference engine also supplies
reflexivity and transitivity for free. Prices can count rules, encoded bits
or another additive resource.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

open Compression

abbrev Library := Finset Rule

def cost (price : Rule → Nat) (rs : Library) := ∑ r ∈ rs, price r

def Fits (names : Nat) (u : Finset Term) (w : Table) (rs : Library) :=
  10 * nodes names w (row u rs) ≤ 11 * optimal names w

variable {names : Nat} {u : Finset Term} {w : Table} {rs lib ref group : Library}

theorem cost_mono (price : Rule → Nat) (sub : rs ⊆ lib) : cost price rs ≤ cost price lib :=
  Finset.sum_le_sum_of_subset sub

theorem Fits.mono (hw : Covered w u) (h : Fits names u w rs) (sub : rs ⊆ lib) :
    Fits names u w lib :=
  (Nat.mul_le_mul_left 10 (storage_mono names hw (Finset.Subset.refl u) sub)).trans h

/-- A comparison theory used to witness failure need not be in the library. -/
theorem mandatory (hw : Covered w u) (sound : ∀ r ∈ ref, r.Sound)
    (test : 11 * nodes names w (row u ref) <
      10 * nodes names w (row u (lib \ group)))
    (sub : rs ⊆ lib) (fits : Fits names u w rs) :
    ∃ r ∈ rs, r ∈ group := by
  classical
  by_contra! hn
  have hs : rs ⊆ lib \ group := fun r hr => Finset.mem_sdiff.mpr ⟨sub hr, hn r hr⟩
  have ho : optimal names w ≤ nodes names w (row u ref) :=
    nodes_le hw _ _ (row_sound sound)
  exact test.not_ge ((fits.mono hw hs).trans (Nat.mul_le_mul_left 11 ho))

theorem cost_floor {I : Type} (indices : Finset I) (groups : I → Library)
    (price : Rule → Nat) (lower : I → Nat)
    (cheap : ∀ i ∈ indices, ∀ r ∈ groups i, lower i ≤ price r)
    (apart : ∀ i ∈ indices, ∀ j ∈ indices, ∀ r ∈ groups i, r ∈ groups j → i = j)
    (hw : Covered w u) (sound : ∀ r ∈ ref, r.Sound)
    (test : ∀ i ∈ indices, 11 * nodes names w (row u ref) <
      10 * nodes names w (row u (lib \ groups i)))
    (sub : rs ⊆ lib) (fits : Fits names u w rs) :
    ∑ i ∈ indices, lower i ≤ cost price rs := by
  classical
  have pick (i : I) (hi : i ∈ indices) := mandatory hw sound (test i hi) sub fits
  let : Nonempty Rule := ⟨reflRule⟩
  choose! f hf hg using pick
  have inj : Set.InjOn f (indices : Set I) := by
    intro i hi j hj he
    exact apart i hi j hj _ (hg i hi) (he.symm ▸ hg j hj)
  have ins : indices.image f ⊆ rs := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact hf i hi
  calc
    _ ≤ ∑ i ∈ indices, price (f i) := Finset.sum_le_sum fun i hi => cheap i hi _ (hg i hi)
    _ = ∑ r ∈ indices.image f, price r := (Finset.sum_image inj).symm
    _ ≤ cost price rs := Finset.sum_le_sum_of_subset ins

/-- Overlapping groups may share a rule's price. Scale all prices to
integers to use rational weights. -/
theorem packing {I : Type} (indices : Finset I) (groups : I → Library)
    (price : Rule → Nat) (weight : I → Nat)
    (budget : ∀ r ∈ lib, (∑ i ∈ indices, if r ∈ groups i then weight i else 0) ≤ price r)
    (hw : Covered w u) (sound : ∀ r ∈ ref, r.Sound)
    (test : ∀ i ∈ indices, 11 * nodes names w (row u ref) <
      10 * nodes names w (row u (lib \ groups i)))
    (sub : rs ⊆ lib) (fits : Fits names u w rs) :
    ∑ i ∈ indices, weight i ≤ cost price rs := by
  calc
    _ ≤ ∑ i ∈ indices, ∑ r ∈ rs, if r ∈ groups i then weight i else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨r, hr, hg⟩ := mandatory hw sound (test i hi) sub fits
      simpa only [hg, ↓reduceIte] using
        (Finset.single_le_sum (f := fun x => if x ∈ groups i then weight i else 0)
          (fun _ _ => Nat.zero_le _) hr)
    _ ≤ cost price rs := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun r hr => budget r (sub hr)

/-- A successful core whose individual deletions fail even with all
alternatives present is the least successful sublibrary. -/
theorem least_core {core : Library} (hw : Covered w u)
    (sound : ∀ r ∈ ref, r.Sound) (ok : Fits names u w core)
    (test : ∀ r ∈ core, 11 * nodes names w (row u ref) <
      10 * nodes names w (row u (lib \ {r}))) (sub : rs ⊆ lib) :
    Fits names u w rs ↔ core ⊆ rs := by
  refine ⟨fun fits r hr => ?_, fun hs => ok.mono hw hs⟩
  obtain ⟨x, hx, he⟩ := mandatory hw sound (test r hr) sub fits
  exact Finset.mem_singleton.mp he ▸ hx

end Hstar.EGraph.Horn
