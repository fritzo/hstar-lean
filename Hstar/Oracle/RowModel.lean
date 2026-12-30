module

public import Hstar.Oracle.RowTheory
public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.ClassOpsModel
import Hstar.Oracle.ClassChoice

/-! # Realizing tables by shallow membership tests

The two fields x,y are stored as {x,{x,y}}. Foundation rules out the
opposite orientation. The test need only be exact on this image.
-/

@[expose] public section
namespace Hstar.Membership.Rows
open Classes Classes.Domain

def tag (x y : Ground) : Ground := {x,{x,y}}

private theorem fields (a b x y : Ground) :
    x ∈ tag a b ∧ (∀ w, w ∈ tag a b → w = x ∨ Pair mem (items w) (items x) (items y)) ↔
      a = x ∧ b = y := by
  have ne : ({a,b} : Ground) ≠ a := by
    intro h
    have j : a ∈ ({a,b} : Ground) := ZFSet.mem_pair.mpr (.inl rfl)
    rw [h] at j
    exact ZFSet.mem_irrefl a j
  constructor
  · rintro ⟨i,h⟩
    rcases ZFSet.mem_pair.mp i with rfl|rfl
    · have k := (h {x,b} (ZFSet.mem_pair.mpr (.inr rfl))).resolve_left ne
      have e := (k (items b)).mp (member.mpr (ZFSet.mem_pair.mpr (.inr rfl)))
      refine ⟨rfl,?_⟩
      rcases e with j|j
      · have f := member.mp ((k (items y)).mpr (.inr rfl))
        exact ((ZFSet.mem_pair.mp f).elim (fun l => l.trans (injective j).symm) id).symm
      exact injective j
    have k := (h a (ZFSet.mem_pair.mpr (.inl rfl))).resolve_left (Ne.symm ne)
    exact (ZFSet.mem_asymm (ZFSet.mem_pair.mpr (.inl rfl) : a ∈ ({a,b} : Ground))
      (member.mp ((k _).mpr (.inl rfl)))).elim
  rintro ⟨rfl,rfl⟩
  refine ⟨ZFSet.mem_pair.mpr (.inl rfl),fun w i => ?_⟩
  rcases ZFSet.mem_pair.mp i with rfl|rfl
  · exact .inl rfl
  right
  intro z
  constructor
  · rintro ⟨u,rfl,j⟩
    exact (ZFSet.mem_pair.mp j).imp (congrArg items) (congrArg items)
  rintro (rfl|rfl)
  · exact member.mpr (ZFSet.mem_pair.mpr (.inl rfl))
  exact member.mpr (ZFSet.mem_pair.mpr (.inr rfl))

private def table (p : Carrier → Carrier → Prop) : Carrier :=
  {z | ∃ a b, z = tag a b ∧ p (items a) (items b)}

theorem row_model (p : Carrier → Carrier → Prop) : Row mem p := by
  refine ⟨table p,fun x i y j => ?_⟩
  obtain ⟨x,rfl⟩ := principal i
  obtain ⟨y,rfl⟩ := principal j
  constructor
  · rintro ⟨_,⟨_,rfl,a,b,rfl,t⟩,u,v⟩
    obtain ⟨rfl,rfl⟩ := (fields a b x y).mp
      ⟨member.mp u,fun w k => (v _ (member.mpr k)).imp (fun h => injective h) id⟩
    exact t
  intro k
  obtain ⟨u,v⟩ := (fields x y x y).mpr ⟨rfl,rfl⟩
  refine ⟨_,element.mpr ⟨x,y,rfl,k⟩,member.mpr u,?_⟩
  rintro _ ⟨w,rfl,l⟩
  exact (v w l).imp_left (congrArg items)

theorem maps_model : Maps mem := by
  intro c k a i
  obtain ⟨s,rfl⟩ := principal i
  let T := {x : s // ∃ y : Ground, Cell mem c (items x.val) (items y)}
  let f (x : T) := x.property.choose
  refine ⟨_,isSet (ZFSet.range f),fun b j => ?_⟩
  obtain ⟨y,rfl⟩ := principal j
  rw [member,ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,member.mpr x.val.property,x.property.choose_spec⟩
  rintro ⟨_,⟨x,rfl,l⟩,m⟩
  let t : T := ⟨⟨x,l⟩,y,m⟩
  exact ⟨t,injective (k _ (isSet x) _ (isSet (f t)) _ (isSet y) ⟨t.property.choose_spec,m⟩)⟩

theorem model : models mem theory := (theory_iff mem).mpr
  ⟨Domain.ext,Domain.union,Domain.power,operations.limit,Domain.foundation,Domain.choice,
   row_model _,fun _ _ => row_model _,fun _ _ => row_model _,fun _ _ => row_model _,maps_model⟩

end Hstar.Membership.Rows
