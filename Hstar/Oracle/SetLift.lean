module

public import Mathlib.SetTheory.ZFC.Basic

/-! # A universe of sets inside a higher universe

Lift a set by taking the range of the recursively lifted members.
The image of the entire lower universe is now itself a set.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Hierarchy
universe u

def up : ZFSet.{u} → ZFSet.{u + 1} :=
  ZFSet.mem_wf.fix fun x f => ZFSet.range fun i : x => f i.val i.property

theorem up_eq (x : ZFSet.{u}) : up.{u} x = ZFSet.range (fun i : x => up.{u} i.val) := by
  conv => lhs; unfold up; rw [WellFounded.fix_eq]
  rfl

theorem member (x : ZFSet.{u}) (y : ZFSet.{u + 1}) : y ∈ up.{u} x ↔ ∃ z ∈ x, up.{u} z = y := by
  rw [up_eq,ZFSet.mem_range]
  simp

theorem faithful : Function.Injective up.{u} := by
  intro x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    intro y k
    apply ZFSet.ext
    intro z
    constructor
    · intro i
      obtain ⟨a,j,t⟩ := (member y _).mp (k ▸ (member x _).mpr ⟨z,i,rfl⟩)
      exact ih z i t.symm ▸ j
    intro i
    obtain ⟨a,j,t⟩ := (member x _).mp (k.symm ▸ (member y _).mpr ⟨z,i,rfl⟩)
    exact ih a j t ▸ j

theorem reflects (x y : ZFSet.{u}) : up.{u} x ∈ up.{u} y ↔ x ∈ y := by
  rw [member]
  exact ⟨fun ⟨_,j,k⟩ => faithful k ▸ j,fun i => ⟨x,i,rfl⟩⟩

def level := ZFSet.range up.{u}

theorem inside (x : ZFSet.{u}) : up.{u} x ∈ level.{u} := ZFSet.mem_range_self x

theorem transitive {x y : ZFSet.{u + 1}} (h : x ∈ level.{u}) (i : y ∈ x) : y ∈ level.{u} := by
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp h
  obtain ⟨z,_,rfl⟩ := (member a y).mp i
  exact inside _

end Hstar.Membership.Hierarchy
