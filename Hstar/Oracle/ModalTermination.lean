module

public import Hstar.Oracle.ModalClosure
import Hstar.Oracle.OpenGraph

/-! # Two rules for combining termination proofs

Quasi-commutation suffices for union. A cover of the transitive closure
by two terminating relations suffices for termination of the original
relation. The second proof takes sinks twice along a putative path.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Relation

variable {f g t : Completion} {R T : ℕ → ℕ → Prop}

theorem Total.minimal (h : Total f) {X : Set ℕ} (sub : operator f X ⊆ X) :
    X = Set.univ := by
  have le := (operator f).lfp_le sub
  rw [show (operator f).lfp = Set.univ from h] at le
  exact Set.Subset.antisymm (Set.subset_univ _) le

/-- Every nonempty set has a vertex with no successor in the set. -/
theorem Box.sink (h : Box f R) (ht : Total f) {U : Set ℕ} (hu : U.Nonempty) :
    ∃ i ∈ U, ∀ j ∈ U, ¬ R i j := by
  by_contra bad
  have sub : operator f Uᶜ ⊆ Uᶜ := by
    intro i hi hiu
    exact bad ⟨i,hiu,fun j hj e => (h _ _).mp hi j e hj⟩
  obtain ⟨i,hi⟩ := hu
  exact (show i ∈ Uᶜ by rw [ht.minimal sub]; trivial) hi

/-- For the joint least fixed point it suffices to push one step of g
past one step of f, allowing any finite continuation after the new f. -/
theorem Total.quasi (hf : Total f) (hg : Total g)
    (le : step (product g f) ≤ step (product f (paths (f ⊔ g)))) :
    Total (f ⊔ g) := by
  let X := (operator (f ⊔ g)).lfp
  have fix : X = operator f X ∩ operator g X :=
    (operator (f ⊔ g)).map_lfp.symm.trans (operator_join _ _ _)
  have inv : X ⊆ operator (paths (f ⊔ g)) X :=
    paths_greatest Set.Subset.rfl (operator (f ⊔ g)).map_lfp.ge
  have stable : operator f X ⊆ operator g (operator f X) := by
    have c := (step_order _ _).mp le X
    rw [operator_product, operator_product] at c
    exact ((operator f).mono inv).trans c
  obtain ⟨S,hs⟩ := hg.box
  let Y := {i | i ∈ operator f X → i ∈ X}
  have closed : operator g Y ⊆ Y := by
    intro i hi h
    apply fix.ge
    exact ⟨h,(hs _ _).mpr fun j e => (hs _ _).mp hi j e ((hs _ _).mp (stable h) j e)⟩
  have allY := hg.minimal closed
  exact hf.minimal (X := X) fun i => (show i ∈ Y by rw [allY]; trivial)

theorem Total.commute (hf : Total f) (hg : Total g)
    (le : step (product g f) ≤ step (product f g)) : Total (f ⊔ g) := by
  apply hf.quasi hg
  apply le.trans
  rw [step_order]
  intro X
  rw [operator_product, operator_product]
  have h := paths_invariant (f ⊔ g) X
  rw [operator_join] at h
  exact (operator f).mono (show operator (paths (f ⊔ g)) X ⊆ operator g X from
    fun _ hi => (operator g).mono (paths_sub _ _) (h hi).2)

/-- In an infinite sequence there are arbitrarily late positions
with no edge of the first relation to any later position. Taking a
sink for the second relation among those positions misses both colors. -/
private theorem uncovered (hf : Total f) (hg : Total g) (hr : Box f R) (ht : Box g T)
    (p : ℕ → ℕ) : ∃ i j, i < j ∧ ¬ (R (p i) (p j) ∨ T (p i) (p j)) := by
  let good := fun i => ∀ j, i < j → ¬ R (p i) (p j)
  have often (n : ℕ) : ∃ i, n ≤ i ∧ good i := by
    obtain ⟨_,⟨i,hi,rfl⟩,sink⟩ := hr.sink hf
      (U := p '' Set.Ici n) ⟨p n, n, Nat.le_refl n, rfl⟩
    exact ⟨i,hi,fun j hj => sink _ ⟨j,le_trans hi hj.le,rfl⟩⟩
  obtain ⟨n,_,hn⟩ := often 0
  obtain ⟨_,⟨i,hi,rfl⟩,sink⟩ := ht.sink hg
    (U := p '' {i | good i}) ⟨p n,n,hn,rfl⟩
  obtain ⟨j,hj,hgood⟩ := often (i+1)
  exact ⟨i,j,hj,fun e => e.elim (hi j hj) (sink _ ⟨j,hgood,rfl⟩)⟩

theorem Total.cover (hf : Total f) (hg : Total g)
    (le : step (positive t) ≤ step (f ⊔ g)) : Total t := by
  obtain ⟨R,hr⟩ := hf.box
  obtain ⟨T,ht⟩ := hg.box
  have full : operator t Set.univ = Set.univ := by
    have sub := (step_order _ _).mp le Set.univ
    rw [positive_at] at sub
    apply Set.eq_univ_of_forall
    intro i
    exact (operator t).mono (Set.subset_univ _) (sub ((hr.join ht _ _).mpr fun _ _ => trivial))
  obtain ⟨U,hu⟩ := (box_iff t).mpr ((full_iff _).mpr full)
  have inc := (hu.positive.order (hr.join ht)).mp le
  apply (StreamOrder.total_iff_no_path hu).mpr
  rintro ⟨p,hp⟩
  obtain ⟨i,j,hij,bad⟩ := uncovered hf hg hr ht p
  apply bad
  apply inc
  clear bad
  induction j, hij using Nat.le_induction with
  | base => exact .single (hp i)
  | succ j _ ih => exact .tail ih (hp j)

end Hstar.Observation.Completion.Kernel
