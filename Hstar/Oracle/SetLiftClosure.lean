module

public import Hstar.Oracle.SetLift

/-! # Closure in a larger universe, including external partial images -/

@[expose] public noncomputable section
namespace Hstar.Membership.Hierarchy
universe u
variable {x y z : ZFSet.{u + 1}}

theorem full (a : ZFSet.{u}) (h : ∀ w ∈ y, w ∈ up a) :
    ∃ b ∈ a.powerset, up b = y := by
  let b := ZFSet.sep (fun w => up w ∈ y) a
  refine ⟨b,ZFSet.mem_powerset.mpr (fun _ i => (ZFSet.mem_sep.mp i).1),?_⟩
  apply ZFSet.ext
  intro w
  rw [member]
  constructor
  · rintro ⟨j,k,rfl⟩
    exact (ZFSet.mem_sep.mp k).2
  intro k
  obtain ⟨j,l,rfl⟩ := (member ..).mp (h w k)
  exact ⟨j,ZFSet.mem_sep.mpr ⟨l,k⟩,rfl⟩

theorem power (a : ZFSet.{u}) : up a.powerset = (up a).powerset := by
  apply ZFSet.ext
  intro w
  rw [member,ZFSet.mem_powerset]
  constructor
  · rintro ⟨b,i,rfl⟩ z j
    obtain ⟨y,k,rfl⟩ := (member ..).mp j
    exact (reflects ..).mpr (ZFSet.mem_powerset.mp i k)
  exact fun h => full a (fun _ i => h i)

theorem union (a : ZFSet.{u}) : up (ZFSet.sUnion a) = ZFSet.sUnion (up a) := by
  apply ZFSet.ext
  intro w
  rw [member,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨b,i,rfl⟩
    obtain ⟨z,j,k⟩ := ZFSet.mem_sUnion.mp i
    exact ⟨up z,(reflects ..).mpr j,(reflects ..).mpr k⟩
  rintro ⟨z,j,k⟩
  obtain ⟨b,l,rfl⟩ := (member ..).mp j
  obtain ⟨c,m,rfl⟩ := (member ..).mp k
  exact ⟨c,ZFSet.mem_sUnion.mpr ⟨b,l,m⟩,rfl⟩

theorem pair (a b : ZFSet.{u}) : up ({a,b} : ZFSet.{u}) = {up a,up b} := by
  apply ZFSet.ext
  intro w
  rw [member,ZFSet.mem_pair]
  constructor
  · rintro ⟨c,i,rfl⟩
    exact (ZFSet.mem_pair.mp i).imp (congrArg up) (congrArg up)
  rintro (rfl|rfl)
  · exact ⟨_,ZFSet.mem_pair.mpr (.inl rfl),rfl⟩
  exact ⟨_,ZFSet.mem_pair.mpr (.inr rfl),rfl⟩

theorem empty : up (∅ : ZFSet.{u}) = ∅ := by
  apply ZFSet.ext
  simp [member]

theorem successor (a : ZFSet.{u}) : up (insert a a) = insert (up a) (up a) := by
  apply ZFSet.ext
  intro w
  rw [member,ZFSet.mem_insert_iff,member]
  constructor
  · rintro ⟨z,i,rfl⟩
    exact (ZFSet.mem_insert_iff.mp i).imp (congrArg up) fun j => ⟨_,j,rfl⟩
  rintro (rfl|⟨z,i,rfl⟩)
  · exact ⟨_,ZFSet.mem_insert _ _,rfl⟩
  exact ⟨_,ZFSet.mem_insert_of_mem _ i,rfl⟩

theorem image (p : ZFSet.{u + 1} → ZFSet.{u + 1} → Prop)
    (a : ZFSet.{u}) (k : ∀ x ∈ up a, ∀ y ∈ level.{u}, ∀ z ∈ level.{u}, p x y → p x z → y = z) :
    ∃ b ∈ level.{u}, ∀ y, y ∈ b ↔ y ∈ level.{u} ∧ ∃ x ∈ up a, p x y := by
  let X := {i : a // ∃ z, p (up i.val) (up z)}
  let f : X → ZFSet.{u} := fun i => i.property.choose
  refine ⟨_,inside (ZFSet.range f),fun y => ?_⟩
  rw [member]
  constructor
  · rintro ⟨z,i,rfl⟩
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp i
    exact ⟨inside _,_,(reflects ..).mpr j.val.property,j.property.choose_spec⟩
  rintro ⟨h,x,i,j⟩
  obtain ⟨z,rfl⟩ := ZFSet.mem_range.mp h
  obtain ⟨t,l,rfl⟩ := (member ..).mp i
  let w : X := ⟨⟨t,l⟩,z,j⟩
  exact ⟨f w,ZFSet.mem_range_self _,k _ i _ (inside _) _ h w.property.choose_spec j⟩

end Hstar.Membership.Hierarchy
