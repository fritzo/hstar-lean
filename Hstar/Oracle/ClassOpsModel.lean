module

public import Hstar.Oracle.ClassDomain
public import Hstar.Oracle.ClassOps
import Hstar.Oracle.ClassModel

/-! # A class model of the finite relation algebra

The graph of every binary predicate on sets is a class. The image of a
partial function on a set is small. Neither claim needs a class-sized
choice oracle in the object theory.
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Classes.Domain

private theorem pair_iff {a : Carrier} {x y : Ground} :
    Pair mem a (items x) (items y) ↔ a = items ({x,y} : Ground) := by
  have k : Pair mem (items ({x,y} : Ground)) (items x) (items y) := by
    intro b
    constructor
    · rintro ⟨z,rfl,i⟩
      exact (ZFSet.mem_pair.mp i).imp (congrArg items) (congrArg items)
    rintro (rfl|rfl)
    · exact member.mpr (ZFSet.mem_pair.mpr (.inl rfl))
    · exact member.mpr (ZFSet.mem_pair.mpr (.inr rfl))
  exact ⟨fun j => ext _ _ fun z => (j z).trans (k z).symm,fun e => e.symm ▸ k⟩

private theorem packed {x y z : Ground} :
    Packed mem (items z) (items x) (items y) ↔ z = ZFSet.pair x y := by
  have e : ({x,x} : Ground) = {x} := by ext; simp
  constructor
  · rintro ⟨a,b,i,j,k⟩
    rw [pair_iff.mp i,pair_iff.mp j,e] at k
    exact injective (pair_iff.mp k)
  rintro rfl
  exact ⟨_,_,pair_iff.mpr (by rw [e]),pair_iff.mpr rfl,pair_iff.mpr rfl⟩

private def code (p : Ground → Ground → Prop) : Carrier :=
  {z | ∃ x y, z = ZFSet.pair x y ∧ p x y}

private theorem decode {p : Ground → Ground → Prop} {x y : Ground} :
    Hit mem (code p) (items x) (items y) ↔ p x y := by
  constructor
  · rintro ⟨_,⟨z,rfl,a,b,i,j⟩,k⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_injective ((packed.mp k).symm.trans i)
    exact j
  exact fun j => ⟨_,element.mpr ⟨x,y,rfl,j⟩,packed.mpr rfl⟩

theorem binary (p : Carrier → Carrier → Prop) : Binary mem p := by
  refine ⟨code (fun x y => p (items x) (items y)),fun x i y j => ?_⟩
  obtain ⟨_,rfl⟩ := principal i
  obtain ⟨_,rfl⟩ := principal j
  exact decode

private theorem functional (f : Ground → Ground) : Functional mem (code (fun x y => f x = y)) := by
  intro a i
  obtain ⟨x,rfl⟩ := principal i
  refine ⟨_,isSet (f x),decode.mpr rfl,fun z j k => ?_⟩
  obtain ⟨_,rfl⟩ := principal j
  exact congrArg items (decode.mp k).symm

private theorem images : Images mem := by
  intro c a i k
  obtain ⟨s,rfl⟩ := principal i
  let T := {x : s // ∃ y : Ground, Hit mem c (items x.val) (items y)}
  let f (x : T) := x.property.choose
  refine ⟨_,isSet (ZFSet.range f),fun b j => ?_⟩
  obtain ⟨y,rfl⟩ := principal j
  rw [member,ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,member.mpr x.val.property,x.property.choose_spec⟩
  rintro ⟨_,⟨x,rfl,l⟩,m⟩
  let t : T := ⟨⟨x,l⟩,y,m⟩
  exact ⟨t,injective (k _ (member.mpr l) _ (isSet (f t)) _ (isSet y) ⟨t.property.choose_spec,m⟩)⟩

private theorem limit : Limit mem := by
  refine ⟨_,isSet ZFSet.omega,⟨_,member.mpr ZFSet.omega_zero,?_⟩,?_⟩
  · rintro _ ⟨x,_,i⟩
    exact ZFSet.notMem_empty x i
  rintro _ ⟨x,rfl,i⟩
  refine ⟨_,member.mpr (ZFSet.omega_succ i),fun z => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl,j⟩
    exact (ZFSet.mem_insert_iff.mp j).symm.imp member.mpr (congrArg items)
  rintro (⟨y,rfl,j⟩|rfl)
  · exact member.mpr (ZFSet.mem_insert_of_mem x j)
  · exact member.mpr (ZFSet.mem_insert _ _)

theorem operations : Operations mem where
  eq := binary _
  mem := binary _
  constant _ _ := binary _
  neg _ := binary _
  converse _ := binary _
  meet _ _ := binary _
  comp _ _ := binary _
  split := by
    let f (w : Ground × Ground) := ZFSet.pair w.1 w.2
    have k : Function.Injective f := by
      intro a b i
      exact Prod.ext (ZFSet.pair_injective i).1 (ZFSet.pair_injective i).2
    refine ⟨_,_,functional (fun z => (Function.invFun f z).1),
      functional (fun z => (Function.invFun f z).2),fun a i b j => ?_⟩
    obtain ⟨x,rfl⟩ := principal i
    obtain ⟨y,rfl⟩ := principal j
    refine ⟨_,isSet (f (x,y)),decode.mpr ?_,decode.mpr ?_⟩ <;>
      rw [Function.leftInverse_invFun k (x,y)]
  images := images
  limit := limit

theorem relational_model : models mem relational :=
  (relational_iff mem).mpr ⟨(withChoice_iff mem).mp satisfies,operations⟩

end Hstar.Membership.Classes.Domain
