module

public import Hstar.Oracle.ClassLaws
public import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Order.WellFounded

/-! # A class structure in one higher universe

Class membership is ordinary membership after identifying each set
with its class of elements. An element of a class must be a set.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Classes.Domain
universe v
abbrev Ground := ZFSet.{v}
abbrev Carrier := Set Ground.{v}
def items (x : Ground) : Carrier := x
def mem (a b : Carrier) := ∃ x : Ground, items x = a ∧ x ∈ b
variable {a b : Carrier} {x y : Ground}

theorem injective : Function.Injective items := SetLike.coe_injective

theorem element : mem (items x) a ↔ x ∈ a := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨z,e,h⟩
  exact injective e ▸ h

theorem member : mem (items x) (items y) ↔ x ∈ y := element

theorem isSet (x : Ground) : IsSet mem (items x) :=
  ⟨items ({x} : Ground),member.mpr (ZFSet.mem_singleton.mpr rfl)⟩

theorem principal (h : IsSet mem a) : ∃ x, items x = a := by
  obtain ⟨_,x,k,_⟩ := h
  exact ⟨x,k⟩

theorem ext (a b : Carrier) (h : ∀ z, mem z a ↔ mem z b) : a = b :=
  Set.ext fun x => element.symm.trans ((h (items x)).trans element)

theorem sub_iff : Sub mem a b ↔ a ⊆ b := by
  refine ⟨fun h _ i => element.mp (h _ (element.mpr i)),?_⟩
  rintro h _ ⟨x,rfl,i⟩
  exact element.mpr (h i)

theorem subset (i : Sub mem a b) (j : IsSet mem b) : IsSet mem a := by
  obtain ⟨u,rfl⟩ := principal j
  have h : items (ZFSet.sep (fun z => z ∈ a) u) = a :=
    Set.ext fun _ => ZFSet.mem_sep.trans ⟨And.right,fun k => ⟨sub_iff.mp i k,k⟩⟩
  exact h ▸ isSet _

theorem form {p : Carrier → Prop} (h : ∀ x, p x → IsSet mem x) : ClassOf mem p := by
  refine ⟨{x | p (items x)},fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl,i⟩
    exact i
  intro i
  obtain ⟨y,rfl⟩ := principal (h x i)
  exact element.mpr i

theorem pair (a b : Carrier) (h : IsSet mem a ∧ IsSet mem b) :
    SetOf mem (fun x => x = a ∨ x = b) := by
  obtain ⟨x,rfl⟩ := principal h.1
  obtain ⟨y,rfl⟩ := principal h.2
  refine ⟨_,isSet ({x,y} : Ground),fun z => ⟨?_,?_⟩⟩
  · rintro ⟨w,rfl,k⟩
    exact (ZFSet.mem_pair.mp k).imp (congrArg items) (congrArg items)
  rintro (rfl|rfl)
  · exact member.mpr (ZFSet.mem_pair.mpr (.inl rfl))
  · exact member.mpr (ZFSet.mem_pair.mpr (.inr rfl))

theorem union (a : Carrier) (h : IsSet mem a) : SetOf mem (UnionMem mem a) := by
  obtain ⟨x,rfl⟩ := principal h
  refine ⟨_,isSet (ZFSet.sUnion x),fun z => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl,k⟩
    obtain ⟨w,e,l⟩ := ZFSet.mem_sUnion.mp k
    exact ⟨_,member.mpr e,member.mpr l⟩
  rintro ⟨_,⟨w,rfl,e⟩,⟨y,rfl,l⟩⟩
  exact member.mpr (ZFSet.mem_sUnion.mpr ⟨w,e,l⟩)

theorem power (a : Carrier) (h : IsSet mem a) : SetOf mem (fun x => Sub mem x a) := by
  obtain ⟨x,rfl⟩ := principal h
  refine ⟨_,isSet x.powerset,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl,k⟩
    exact sub_iff.mpr (ZFSet.coe_subset_coe.mpr (ZFSet.mem_powerset.mp k))
  intro k
  obtain ⟨y,rfl⟩ := principal (subset k h)
  exact member.mpr (ZFSet.mem_powerset.mpr (ZFSet.coe_subset_coe.mp (sub_iff.mp k)))

theorem infinity : ∃ a, IsSet mem a ∧ (∃ x, mem x a) ∧ ∀ x, mem x a → ∃ y, mem y a ∧ mem x y := by
  refine ⟨_,isSet ZFSet.omega,⟨_,member.mpr ZFSet.omega_zero⟩,?_⟩
  rintro _ ⟨x,rfl,i⟩
  exact ⟨_,member.mpr (ZFSet.omega_succ i),member.mpr (ZFSet.mem_insert _ _)⟩

theorem foundation (a : Carrier) (h : ∃ x, mem x a) :
    ∃ x, mem x a ∧ ∀ y, mem y a → ¬mem y x := by
  obtain ⟨_,x,_,u⟩ := h
  obtain ⟨y,v,k⟩ := ZFSet.mem_wf.has_min a ⟨x,u⟩
  refine ⟨_,element.mpr v,?_⟩
  rintro _ ⟨z,rfl,w⟩ e
  exact k z w (member.mp e)

end Hstar.Membership.Classes.Domain
