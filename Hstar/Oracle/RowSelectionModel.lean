module

public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.RowModel
public import Hstar.Oracle.RowSelection
import Mathlib.Order.WellFounded

/-! # A selected subtable exists in the class model

The selector belongs to the stock, but the operation assigning a
selector to an arbitrary table is external to that stock.
-/

@[expose] public section
namespace Hstar.Membership.Rows
open Classes Relations
universe u
variable {α : Type u} {r : α → α → Prop}

def selectRule : Sentence :=
  .all (.ex (allSets (allSets
    (.and (.imp (cell 3 1 0) (someSet (cell 3 2 0)))
      (.imp (cell 2 1 0) (.and (cell 3 1 0)
        (allSets (.and (.imp (cell 3 2 0) (.eq 1 0))
          (.imp (cell 4 2 0) (.neg (.mem 0 1)))))))))))

def Selectable (r : α → α → Prop) :=
  ∀ p, ∃ q, ∀ x, IsSet r x → ∀ y, IsSet r y →
    (Cell r p x y → ∃ z, IsSet r z ∧ Cell r q x z) ∧
    (Cell r q x y → Cell r p x y ∧ ∀ z, IsSet r z →
      (Cell r q x z → y = z) ∧ (Cell r p x z → ¬ r z y))

theorem selectRule_iff (r : α → α → Prop) : holds r selectRule ↔ Selectable r := Iff.rfl

theorem selection (h : Laws r) (k : Selectable r) :
    Selection (belongs r) (Named r) := by
  rintro p ⟨c,a⟩
  obtain ⟨q,b⟩ := k c
  let t : Rel (Sets r) := fun x y => Cell r q x.val y.val
  have n : Named r t := ⟨q,fun _ _ => Iff.rfl⟩
  have s : Selects (belongs r) p t := by
    constructor
    · intro x y i
      obtain ⟨z,j,m⟩ := (b _ x.2 _ y.2).1 ((a x y).mpr i)
      exact ⟨⟨z,j⟩,m⟩
    · exact fun x y i => (a x y).mp ((b _ x.2 _ y.2).2 i).1
    · exact fun x y z i j => Subtype.ext ((((b _ x.2 _ y.2).2 i).2 _ z.2).1 j)
    exact fun x y z i j => (((b _ x.2 _ y.2).2 i).2 _ z.2).2 ((a x z).mpr j)
  exact ⟨t,n,s,h.images n s.single⟩

open Domain

theorem model_select : holds mem selectRule := by
  rw [selectRule_iff]
  intro p
  let row (x : Carrier) : Set Ground := {y | Cell mem p x (items y)}
  let minimal (x : Carrier) (y : Ground) := y ∈ row x ∧ ∀ z ∈ row x, z ∉ y
  have exists_min (x : Carrier) (k : (row x).Nonempty) : ∃ y, minimal x y :=
    ZFSet.mem_wf.has_min (row x) k
  let chosen := fun x y => ∃ k : (row x).Nonempty, items (exists_min x k).choose = y
  obtain ⟨q,j⟩ := row_model chosen
  refine ⟨q,fun x a y b => ⟨fun i => ?_,fun i => ?_⟩⟩
  · obtain ⟨y,rfl⟩ := principal b
    have k : (row x).Nonempty := ⟨y,i⟩
    exact ⟨_,isSet _,(j _ a _ (isSet _)).mpr ⟨k,rfl⟩⟩
  obtain ⟨k,rfl⟩ := (j _ a _ b).mp i
  have t := (exists_min x k).choose_spec
  refine ⟨t.1,fun z d => ⟨fun l => ?_,fun l => ?_⟩⟩
  · obtain ⟨_,rfl⟩ := (j _ a _ d).mp l
    rfl
  obtain ⟨z,rfl⟩ := principal d
  exact fun e => t.2 z l (member.mp e)

end Hstar.Membership.Rows
