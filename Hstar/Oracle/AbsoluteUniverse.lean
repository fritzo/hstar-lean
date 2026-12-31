module

public import Hstar.Oracle.UniverseSentence
import Hstar.Oracle.SetLiftClosure

/-! # Closure under all external partial images survives the lift

Pull a relation back along the embedding instead of parsing the graph.
This lets several universes share a single ambient closure test.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
universe u

structure Strong (U : ZFSet.{u}) : Prop where
  trans : ∀ x ∈ U, ∀ y ∈ x, y ∈ U
  pair : ∀ x ∈ U, ∀ y ∈ U, ({x,y} : ZFSet) ∈ U
  union : ∀ x ∈ U, ZFSet.sUnion x ∈ U
  power : ∀ x ∈ U, x.powerset ∈ U
  infinite : WithInfinity relation U
  images : ∀ x ∈ U, ∀ p : ZFSet → ZFSet → Prop,
    (∀ i ∈ x, ∀ y ∈ U, ∀ z ∈ U, p i y → p i z → y = z) →
    ∃ a ∈ U, ∀ y, y ∈ a ↔ y ∈ U ∧ ∃ i ∈ x, p i y

theorem Strong.closed {U : ZFSet.{u}} (s : Strong U) : Closed relation U :=
  ⟨s.trans,
   fun x i y j => ⟨_,s.pair x i y j,fun _ => ZFSet.mem_pair⟩,
   fun x i => ⟨_,s.union x i,fun _ => ZFSet.mem_sUnion⟩,
   fun x i => ⟨_,s.power x i,fun _ => ZFSet.mem_powerset.trans
     ⟨fun h _ j => h j,fun h _ j => h _ j⟩⟩,
   fun x i c f => s.images x i (Rows.Cell relation c)
     fun t j y k z l p q => f t j y k z l ⟨p,q⟩⟩

theorem strong : Strong level.{u} := by
  refine ⟨fun _ i _ j => transitive i j,?_,?_,?_,level_infinite,?_⟩
  · intro x i y j
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp j
    rw [← pair]
    exact inside _
  · intro x i
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    rw [← union]
    exact inside _
  · intro x i
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
    rw [← power]
    exact inside _
  intro x i p
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp i
  exact image p a

theorem lift_infinite {U : ZFSet.{u}} (h : WithInfinity relation U) :
    WithInfinity relation (up U) := by
  obtain ⟨a,i,⟨b,j,k⟩,l⟩ := h
  refine ⟨_,(reflects ..).mpr i,⟨_,(reflects ..).mpr j,?_⟩,?_⟩
  · intro x t
    obtain ⟨y,m,_⟩ := (member ..).mp t
    exact k y m
  intro x t
  obtain ⟨y,m,rfl⟩ := (member ..).mp t
  obtain ⟨z,n,g⟩ := l y m
  have e : z = insert y y := ZFSet.ext fun w => (g w).trans (or_comm.trans
    ZFSet.mem_insert_iff.symm)
  refine ⟨_,(reflects ..).mpr n,fun w => ?_⟩
  rw [e,successor]
  exact ZFSet.mem_insert_iff.trans or_comm

theorem Strong.lift {U : ZFSet.{u}} (s : Strong U) : Strong (up U) := by
  refine ⟨?_,?_,?_,?_,lift_infinite s.infinite,?_⟩
  · intro x i y j
    obtain ⟨a,k,rfl⟩ := (member ..).mp i
    obtain ⟨b,l,rfl⟩ := (member ..).mp j
    exact (reflects ..).mpr (s.trans _ k _ l)
  · intro x i y j
    obtain ⟨a,k,rfl⟩ := (member ..).mp i
    obtain ⟨b,l,rfl⟩ := (member ..).mp j
    rw [← Hierarchy.pair,reflects]
    exact s.pair _ k _ l
  · intro x i
    obtain ⟨a,k,rfl⟩ := (member ..).mp i
    rw [← Hierarchy.union,reflects]
    exact s.union _ k
  · intro x i
    obtain ⟨a,k,rfl⟩ := (member ..).mp i
    rw [← Hierarchy.power,reflects]
    exact s.power _ k
  intro x i p f
  obtain ⟨a,k,rfl⟩ := (member ..).mp i
  obtain ⟨b,l,g⟩ := s.images a k (fun j y => p (up j) (up y))
    fun _ j _ m _ n r t => faithful
      (f _ ((reflects ..).mpr j) _ ((reflects ..).mpr m) _ ((reflects ..).mpr n) r t)
  refine ⟨_,(reflects ..).mpr l,fun y => ?_⟩
  constructor
  · intro h
    obtain ⟨z,j,rfl⟩ := (member ..).mp h
    obtain ⟨m,t,n,r⟩ := (g _).mp j
    exact ⟨(reflects ..).mpr m,_,(reflects ..).mpr n,r⟩
  rintro ⟨m,t,n,r⟩
  obtain ⟨z,j,rfl⟩ := (member ..).mp m
  obtain ⟨w,o,rfl⟩ := (member ..).mp n
  exact (reflects ..).mpr ((g _).mpr ⟨j,w,o,r⟩)

end Hstar.Membership.Hierarchy
