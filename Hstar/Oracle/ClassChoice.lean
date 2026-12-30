module

public import Hstar.Oracle.ClassDomain

/-! # Collection and choice for the class structure

Both uses of choice have small domains. In the covering argument the
selected sets cover every original point. In the choice argument the
disjointness hypothesis guarantees uniqueness of each intersection.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Classes.Domain

theorem capture (a x : Carrier) (h : IsSet mem x ∧ Covers mem a x) :
    ∃ b, IsSet mem b ∧ Sub mem b a ∧ Covers mem b x := by
  obtain ⟨s,rfl⟩ := principal h.1
  have e (i : s) : ∃ y : Ground, y ∈ a ∧ i.val ∈ y := by
    obtain ⟨_,⟨y,rfl,k⟩,l⟩ := h.2 _ (member.mpr i.property)
    exact ⟨y,k,member.mp l⟩
  choose f k l using e
  refine ⟨_,isSet (ZFSet.range f),?_,?_⟩
  · rintro _ ⟨y,rfl,u⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp u
    exact element.mpr (k i)
  rintro _ ⟨y,rfl,u⟩
  let i : s := ⟨y,u⟩
  exact ⟨_,member.mpr (ZFSet.mem_range_self i),member.mpr (l i)⟩

theorem choice : Choice mem := by
  rintro a ⟨ha,u,v⟩
  obtain ⟨s,rfl⟩ := principal ha
  have h (i : s) : ∃ y : Ground, y ∈ i.val := by
    obtain ⟨_,y,_,k⟩ := u _ (member.mpr i.property)
    exact ⟨y,k⟩
  choose f k using h
  refine ⟨_,isSet (ZFSet.range f),?_⟩
  rintro _ ⟨x,rfl,hx⟩
  let i : s := ⟨x,hx⟩
  refine ⟨_,member.mpr (k i),member.mpr (ZFSet.mem_range_self i),?_⟩
  rintro _ ⟨y,rfl,hy⟩ h
  obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp (member.mp h)
  have e : i = j := Subtype.ext (injective (v _ (member.mpr i.property) _
    (member.mpr j.property) ⟨_,member.mpr hy,member.mpr (k j)⟩))
  exact congrArg (fun z => items (f z)) e.symm

end Hstar.Membership.Classes.Domain
