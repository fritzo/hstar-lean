module

public import Hstar.Oracle.RowZFC
public import Hstar.Oracle.RowFactor

/-! # Select minimal outputs and close a family under mixing

Selection on the membership table gives foundation, choice and the
ability to unpack a family containing all singleton subsets. Selection
on partial maps gives replacement.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u
variable {α : Type u} {e p q : Rel α} {ok : Rel α → Prop}
local infixr:75 " ⋆ " => mul

structure Selects (e p q : Rel α) : Prop where
  hit : ∀ x y, p x y → ∃ z, q x z
  sub : ∀ x y, q x y → p x y
  single : Single q
  minimal : ∀ x y z, q x y → p x z → ¬ e z y

def Carries (e q : Rel α) := ∀ a, Small e ((rev e ⋆ q) a)

def Selection (e : Rel α) (ok : Rel α → Prop) :=
  ∀ {p}, ok p → ∃ q, ok q ∧ Selects e p q ∧ Carries e q

def Mix (e : Rel α) := ∀ a, Small e (contains (rev e ⋆ rev e) (rev e) a)

theorem Selects.exact (s : Selects e p q) (k : Single p) : p = q := by
  apply same
  intro x y
  refine ⟨fun a => ?_,s.sub x y⟩
  obtain ⟨z,h⟩ := s.hit x y a
  exact (k x z y (s.sub x z h) a) ▸ h

theorem Selection.images (s : Selection e ok) : Images e ok := by
  intro p j k
  obtain ⟨q,_,h,m⟩ := s j
  rw [h.exact k]
  exact m

namespace Selects
variable (s : Selects e (rev e) q)
include s

theorem foundation (a : α) (u : ∃ x, e x a) : ∃ x, e x a ∧ ∀ y, e y a → ¬ e y x := by
  obtain ⟨x,h⟩ := u
  obtain ⟨y,k⟩ := s.hit a x h
  exact ⟨y,s.sub a y k,fun z => s.minimal a y z k⟩

theorem choice (c : Carries e q) (a : α) (n : ∀ x, e x a → ∃ u, e u x)
    (d : ∀ x, e x a → ∀ y, e y a → (∃ z, e z x ∧ e z y) → x = y) :
    ∃ b, ∀ x, e x a → ∃ u, e u x ∧ e u b ∧ ∀ v, e v x → e v b → v = u := by
  obtain ⟨b,j⟩ := c a
  refine ⟨b,fun x i => ?_⟩
  obtain ⟨z,k⟩ := n x i
  obtain ⟨u,w⟩ := s.hit x z k
  refine ⟨u,s.sub _ _ w,(j u).mpr ⟨x,i,w⟩,?_⟩
  intro v p r
  obtain ⟨y,l,m⟩ := (j v).mp r
  obtain rfl := d x i y l ⟨v,p,s.sub _ _ m⟩
  exact s.single x v u m w

/-- Every member appears as the only possible selection on its singleton. -/
theorem unpack (pairs : Basis.Pairs e) (a : α) :
    (contains (rev e ⋆ rev e) (rev e) ⋆ q) a = (rev e ⋆ rev e) a := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,i,j⟩
    exact i y (s.sub x y j)
  intro i
  obtain ⟨x,j⟩ := pairs y y
  obtain ⟨z,k⟩ := s.hit x y ((j y).mpr (.inl rfl))
  obtain rfl := or_self_iff.mp ((j z).mp (s.sub _ _ k))
  refine ⟨x,fun w l => ?_,k⟩
  exact (or_self_iff.mp ((j w).mp l)).symm ▸ i

theorem union (c : Carries e q) (pairs : Basis.Pairs e) (m : Mix e) (a : α) :
    Small e ((rev e ⋆ rev e) a) := by
  obtain ⟨b,j⟩ := m a
  have u : (rev e ⋆ q) b = (rev e ⋆ rev e) a := by
    rw [← s.unpack pairs a]
    funext y
    exact propext (exists_congr fun x => and_congr (j x) Iff.rfl)
  rw [← u]
  exact c b

end Selects

theorem Mix.power (m : Mix e) (pairs : Basis.Pairs e) (a : α) :
    Small e (fun x => ∀ y, e y x → e y a) := by
  obtain ⟨b,j⟩ := pairs a a
  have v (z) : (rev e ⋆ rev e) b z ↔ e z a := by
    change (∃ y, e y b ∧ e z y) ↔ _
    simp only [j,or_self,exists_eq_left]
  obtain ⟨c,k⟩ := m b
  exact ⟨c,fun x => (k x).trans (forall_congr' fun y => imp_congr Iff.rfl (v y))⟩

theorem Universe.mix (h : Universe e ok) : Mix e := by
  intro a
  obtain ⟨b,k⟩ := h.union a
  obtain ⟨c,j⟩ := h.power b
  exact ⟨c,fun x => (j x).trans (forall_congr' fun y => imp_congr Iff.rfl (k y))⟩

structure SelectionLaws (e : Rel α) (ok : Rel α → Prop) : Prop extends Basis e ok where
  limit : Limit e
  mix : Mix e
  select : Selection e ok

theorem SelectionLaws.universeOf (h : SelectionLaws e ok) : Universe e ok := by
  obtain ⟨q,_,s,c⟩ := h.select h.rows
  change Selects e (rev e) q at s
  have u : Images e ok := Selection.images h.select
  have a := h.pair u h.limit
  exact ⟨h.toBasis,u,s.union c a h.mix,h.mix.power a,h.limit,s.foundation,s.choice c⟩

end Hstar.Membership.Relations
