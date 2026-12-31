module

public import Hstar.Oracle.RowZFC
public import Hstar.Oracle.UniverseSentence

/-! # One small set meeting every relevant row

For every small input family and table, one small set of outputs
suffices to meet every row that meets the universe. With mixing this
implies closure under subsets, pairs, unions, powers and graph images.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {U : α}

def Collect (e : Rel α) (ok : Rel α → Prop) (U : α) :=
  ∀ {p}, ok p → ∀ a, e a U → ∃ b, e b U ∧
    ∀ x, e x a → ∀ y, e y U → p x y → ∃ z, e z b ∧ p x z

def MixIn (e : Rel α) (U : α) :=
  ∀ a, e a U → ∃ b, e b U ∧ ∀ z, e z b ↔ ∀ w, e w z → ∃ x, e x a ∧ e w x

structure Cover (e : Rel α) (ok : Rel α → Prop) (U : α) : Prop where
  trans : ∀ x, e x U → ∀ y, e y x → e y U
  infinite : WithInfinity e U
  mix : MixIn e U
  collect : Collect e ok U

namespace Cover
variable (s : Cover e ok U) (h : Universe e ok)
include s h

theorem bound {x} (i : e x U) : ∃ a, e a U ∧ e x a := by
  obtain ⟨a,j,⟨b,k,_⟩,_⟩ := s.infinite
  obtain ⟨c,m,f⟩ := s.collect (h.point x) a j
  obtain ⟨_,r,rfl⟩ := f b k x i rfl
  exact ⟨c,m,r⟩

theorem down {x z} (i : e x U) (j : ∀ w, e w z → e w x) : e z U := by
  obtain ⟨a,l,k⟩ := s.bound h i
  obtain ⟨b,m,f⟩ := s.mix a l
  exact s.trans _ m z ((f z).mpr fun w t => ⟨x,k,j w t⟩)

theorem pair {x y} (i : e x U) (j : e y U) :
    ∃ a, e a U ∧ ∀ z, e z a ↔ z = x ∨ z = y := by
  obtain ⟨a,m,⟨b,k,empty⟩,g⟩ := s.infinite
  obtain ⟨c,l,f⟩ := g b k
  have ne : b ≠ c := fun r => empty b (r.symm ▸ (f b).mpr (.inr rfl) : e b b)
  have t := h.converse (h.point b)
  obtain ⟨d,n,u⟩ := s.collect (h.join (h.meet t (h.point x))
    (h.meet (h.neg t) (h.point y))) a m
  obtain ⟨_,r,p⟩ := u _ k _ i (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,w,q⟩ := u _ l _ j (.inr ⟨ne,rfl⟩)
  have hx : e x d := (p.resolve_right fun v => v.1 rfl).2.symm ▸ r
  have hy : e y d := (q.resolve_left fun v => ne v.1).2.symm ▸ w
  obtain ⟨v,o⟩ := h.zfc.pair x y
  refine ⟨v,s.down h n ?_,o⟩
  intro z a
  rcases (o z).mp a with rfl|rfl
  · exact hx
  exact hy

theorem power {x} (i : e x U) : ∃ a, e a U ∧ ∀ z, e z a ↔ ∀ w, e w z → e w x := by
  obtain ⟨a,l,k⟩ := s.bound h i
  obtain ⟨b,m,f⟩ := s.mix a l
  obtain ⟨p,g⟩ := h.power x
  exact ⟨p,s.down h m (fun z j => (f z).mpr fun w t => ⟨x,k,(g z).mp j w t⟩),g⟩

theorem closed : Closed e U := by
  refine ⟨s.trans,fun _ i _ j => s.pair h i j,?_,fun _ i => s.power h i,?_⟩
  · intro a i
    obtain ⟨b,m,f⟩ := s.mix a i
    obtain ⟨p,g⟩ := h.union a
    exact ⟨p,s.trans _ m _ ((f p).mpr fun w => (g w).mp),g⟩
  intro a i c k
  have r : ok (Rows.Cell e c) :=
    (h.closed_of_limit h.maps h.limit).represents (n := 1) (Rows.cell 2 0 1) (fun _ => c)
  have t : ok (fun _ y => e y U) :=
    transport (h.comp (h.point U) h.rows) (by simp)
  obtain ⟨b,j,g⟩ := s.collect r a i
  obtain ⟨d,l⟩ := h.image h.maps (h.meet t r) a
    (fun x m y z p q => k x m y p.1 z q.1 ⟨p.2,q.2⟩)
  refine ⟨d,s.down h j ?_,fun y => (l y).trans ?_⟩
  · intro y v
    obtain ⟨x,m,n,p⟩ := (l y).mp v
    obtain ⟨z,w,q⟩ := g x m y n p
    exact (k x m z (s.trans _ j _ w) y n ⟨q,p⟩) ▸ w
  exact ⟨fun ⟨x,m,n,p⟩ => ⟨n,x,m,p⟩,fun ⟨n,x,m,p⟩ => ⟨x,m,n,p⟩⟩

end Cover
end Hstar.Membership.Hierarchy
