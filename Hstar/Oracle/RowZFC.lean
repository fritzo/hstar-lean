module

public import Hstar.Oracle.RowTheory
public import Hstar.Oracle.MembershipZFC

/-! # Set theory from small images and a stock of binary relations -/

@[expose] public section
namespace Hstar.Membership
universe u
variable {α : Type u}

namespace Relations

/-- These assumptions suffice for every instance of both schemas.
Only the chosen stock of tables is subject to the image condition. -/
structure Universe (e : Rel α) (ok : Rel α → Prop) : Prop extends Basis e ok where
  maps : Images e ok
  union : ∀ a, Small e (fun x => ∃ y, e y a ∧ e x y)
  power : ∀ a, Small e (fun x => ∀ y, e y x → e y a)
  limit : Limit e
  foundation : ∀ a, (∃ x, e x a) → ∃ x, e x a ∧ ∀ y, e y a → ¬e y x
  choice : ∀ a, (∀ x, e x a → ∃ u, e u x) →
    (∀ x, e x a → ∀ y, e y a → (∃ z, e z x ∧ e z y) → x = y) →
      ∃ b, ∀ x, e x a → ∃ u, e u x ∧ e u b ∧ ∀ v, e v x → e v b → v = u

theorem Universe.zfc {e : Rel α} {ok : Rel α → Prop} (h : Universe e ok) : ZFC e where
  ext := h.ext
  empty := by
    obtain ⟨_,⟨x,_,i⟩,_⟩ := h.limit
    exact ⟨x,i⟩
  pair := h.pair h.maps h.limit
  union := h.union
  power := h.power
  infinity := h.limit
  foundation := h.foundation
  separation := h.separation h.maps h.limit
  replacement := h.replacement h.maps h.limit
  choice := h.choice

end Relations

namespace Rows
open Classes
variable {r : α → α → Prop}

theorem Laws.universeOf (h : Laws r) : Relations.Universe (belongs r) (Named r) where
  toBasis := h.basis
  maps := h.images
  union a := by
    obtain ⟨b,s,k⟩ := h.union _ a.2
    refine ⟨⟨b,s⟩,fun x => (k x.1).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,i,j⟩
      exact ⟨⟨y,a.1,i⟩,i,j⟩
    rintro ⟨y,i,j⟩
    exact ⟨y.1,i,j⟩
  power a := by
    obtain ⟨b,s,k⟩ := h.power _ a.2
    exact ⟨⟨b,s⟩,fun x => (k x.1).trans
      ⟨fun j y => j y.1,fun j y i => j ⟨y,x.1,i⟩ i⟩⟩
  limit := by
    obtain ⟨a,s,⟨e,i,j⟩,k⟩ := h.limit
    refine ⟨⟨a,s⟩,⟨⟨e,a,i⟩,i,fun z => j z.1⟩,fun x l => ?_⟩
    obtain ⟨y,m,t⟩ := k x.1 l
    exact ⟨⟨y,a,m⟩,m,fun z => (t z.1).trans
      (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)⟩
  foundation := by
    rintro a ⟨x,i⟩
    obtain ⟨y,j,k⟩ := h.foundation a.1 ⟨x.1,i⟩
    exact ⟨⟨y,a.1,j⟩,j,fun z => k z.1⟩
  choice := transversal h.choice

theorem zfc (h : models r theory) : ZFC (belongs r) :=
  ((theory_iff r).mp h).universeOf.zfc

end Rows
end Hstar.Membership
