module

public import Hstar.Oracle.ClassLaws

/-! # Collection by a tagged cover

Tag the output with the entire input set. Foundation then prevents
a cover from silently dropping an input that is itself an output tag.
-/

@[expose] public section
namespace Hstar.Membership.Classes.Laws

universe u
variable {α : Type u} {r : α → α → Prop} (h : Laws r)
include h

theorem asymmetric {x y : α} (i : r x y) (j : r y x) : False := by
  obtain ⟨a,_,k⟩ := h.pair x y ⟨⟨y,i⟩,⟨x,j⟩⟩
  have l := (k x).mpr (.inl rfl)
  have m := (k y).mpr (.inr rfl)
  obtain ⟨z,e,t⟩ := h.foundation a ⟨x,l⟩
  rcases (k z).mp e with rfl | rfl
  · exact t y m j
  · exact t x l i

theorem collection {a : α} {p : α → α → Prop} (s : IsSet r a)
    (total : ∀ x, r x a → ∃ y, IsSet r y ∧ p x y)
    (tags : ClassOf r (fun z => ∃ x, r x a ∧ ∃ y, IsSet r y ∧ p x y ∧
      ∃ u, Pair r u a y ∧ Pair r z x u)) :
    ∃ b, IsSet r b ∧ ∀ x, r x a → ∃ y, r y b ∧ p x y := by
  obtain ⟨c,hc⟩ := tags
  have cover : Covers r c a := by
    intro x i
    obtain ⟨y,j,k⟩ := total x i
    obtain ⟨u,su,t⟩ := h.pair a y ⟨s,j⟩
    obtain ⟨z,_,l⟩ := h.pair x u ⟨⟨a,i⟩,su⟩
    exact ⟨z,(hc z).mpr ⟨x,i,y,j,k,u,t,l⟩,(l x).mpr (.inl rfl)⟩
  obtain ⟨b,sb,sub,hb⟩ := h.capture c a ⟨s,cover⟩
  obtain ⟨d,sd,hd⟩ := h.union b sb
  obtain ⟨e,se,he⟩ := h.union d sd
  refine ⟨e,se,?_⟩
  intro x i
  obtain ⟨z,j,k⟩ := hb x i
  obtain ⟨w,_,y,_,l,u,t,g⟩ := (hc z).mp (sub z j)
  rcases (g x).mp k with rfl | rfl
  · exact ⟨y,(he y).mpr ⟨u,(hd u).mpr ⟨z,j,(g u).mpr (.inr rfl)⟩,(t y).mpr (.inr rfl)⟩,l⟩
  · exact (h.asymmetric i ((t a).mpr (.inl rfl))).elim

end Hstar.Membership.Classes.Laws
