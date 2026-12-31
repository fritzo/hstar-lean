module

public import Hstar.Oracle.UniverseCover
import Hstar.Oracle.UniverseGraph
public import Hstar.Oracle.CommonInfinity

/-! # One stock of selectors and mixtures at all scales

For each designated level, mixtures preserve smallness. A selector
sends a small input to a small image whenever each output is small.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {s : α → Prop} {U : α}

def Preserves (e : Rel α) (s : α → Prop) (a b : α) := ∀ u, s u → e a u → e b u
def Bounded (e : Rel α) (s : α → Prop) (a b : α) := ∀ u, s u → e a u → (∀ y, e y b → e y u) → e b u
def Mixed (e : Rel α) (a b : α) :=
  ∀ z, e z b ↔ ∀ w, e w z → ∃ x, e x a ∧ e w x
def ImageOf (e p : Rel α) (a b : α) :=
  ∀ y, e y b ↔ ∃ x, e x a ∧ p x y

structure Scales (e : Rel α) (ok : Rel α → Prop) (s : α → Prop) : Prop extends Basis e ok where
  trans : ∀ u, s u → ∀ a, e a u → ∀ x, e x a → e x u
  infinite : ∃ a, InductiveSet e a ∧ ∀ u, s u → e a u
  mix : ∀ a, ∃ b, Mixed e a b ∧ Preserves e s a b
  select : ∀ {p}, ok p → ∃ q, ok q ∧ Selects e p q ∧
    ∀ a, ∃ b, ImageOf e q a b ∧ Bounded e s a b

namespace Scales
variable (d : Scales e ok s)
include d

theorem ambient : SelectionLaws e ok := by
  obtain ⟨a,i,_⟩ := d.infinite
  refine ⟨d.toBasis,⟨a,i⟩,fun x => ?_,?_⟩
  · obtain ⟨b,j,_⟩ := d.mix x
    exact ⟨b,j⟩
  intro p j
  obtain ⟨q,k,l,m⟩ := d.select j
  refine ⟨q,k,l,fun x => ?_⟩
  obtain ⟨b,i,_⟩ := m x
  exact ⟨b,i⟩

theorem cover (i : s U) : Cover e ok U := by
  obtain ⟨a,j,k⟩ := d.infinite
  refine ⟨d.trans U i,⟨a,k U i,j⟩,?_,?_⟩
  · intro x l
    obtain ⟨b,m,n⟩ := d.mix x
    exact ⟨b,n U i l,m⟩
  intro p v x l
  have r : ok (fun _ y => e y U) :=
    transport (d.comp (d.point U) d.rows) (by simp)
  obtain ⟨q,_,t,f⟩ := d.select (d.meet v r)
  obtain ⟨b,m,n⟩ := f x
  refine ⟨b,n _ i l ?_,?_⟩
  · intro y w
    obtain ⟨z,_,u⟩ := (m y).mp w
    exact (t.sub z y u).2
  intro y w z u g
  obtain ⟨c,o⟩ := t.hit y z ⟨g,u⟩
  exact ⟨c,(m c).mpr ⟨y,w,o⟩,(t.sub _ _ o).1⟩

end Scales

theorem Cover.bounded (h : Cover e ok U) (g : Universe e ok) {p : Rel α}
    (j : ok p) (k : Single p) {a b} (f : ImageOf e p a b)
    (i : e a U) (l : ∀ y, e y b → e y U) : e b U := by
  obtain ⟨c,m,n⟩ := h.collect j a i
  apply h.down g m
  intro y t
  obtain ⟨x,r,v⟩ := (f y).mp t
  obtain ⟨z,w,o⟩ := n _ r _ (l _ t) v
  exact k x z y o v ▸ w

theorem scales_iff : Scales e ok s ↔ SelectionLaws e ok ∧ ∀ u, s u → passes e u := by
  refine ⟨fun d => ⟨d.ambient,fun u i => (cover_iff d.ambient u).mp (d.cover i)⟩,?_⟩
  rintro ⟨h,g⟩
  obtain ⟨a,j,k⟩ := common_small h
  refine ⟨h.toBasis,fun u i => (g _ i).1.transitive,⟨a,j,fun _ i => k _ (g _ i)⟩,?_,?_⟩
  · intro x
    obtain ⟨b,m⟩ := h.mix x
    refine ⟨b,m,fun u i l => ?_⟩
    obtain ⟨c,n,r⟩ := (g _ i).1.mix _ l
    exact h.ext c b (fun z => (r z).trans (m z).symm) ▸ n
  intro p v
  obtain ⟨q,r,t,f⟩ := h.select v
  refine ⟨q,r,t,fun x => ?_⟩
  obtain ⟨b,m⟩ := f x
  exact ⟨b,m,fun u i => ((cover_iff h u).mpr (g _ i)).bounded h.universeOf r t.single m⟩

/-- Mixing preserves exactly the levels of the original family. -/
theorem Scales.mix_iff (d : Scales e ok s) (i : s U) {a b} (m : Mixed e a b) :
    e b U ↔ e a U := by
  refine ⟨fun j => (d.cover i).down d.ambient.universeOf j
    (fun x k => (m _).mpr fun _ l => ⟨_,k,l⟩),fun j => ?_⟩
  obtain ⟨c,n,p⟩ := d.mix a
  exact d.ext c b (fun z => (n z).trans (m z).symm) ▸ p _ i j

end Hstar.Membership.Hierarchy
