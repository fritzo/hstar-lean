module

public import Hstar.Oracle.SmallRelations

/-! # Smallness is preserved by partial maps

Only globally single-valued relations need to preserve smallness.
One two-point test recovers pairing. Restricting a relation recovers
replacement on a set, and the partial identity gives separation.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {n : Nat}

def Small (e : Rel α) (p : α → Prop) := ∃ a, ∀ x, e x a ↔ p x

def Single (p : Rel α) := ∀ x y z, p x y → p x z → y = z

def Images (e : Rel α) (ok : Rel α → Prop) :=
  ∀ {p}, ok p → Single p → ∀ a, Small e (fun y => ∃ x, e x a ∧ p x y)

def Limit (e : Rel α) := ∃ a, (∃ b, e b a ∧ ∀ x, ¬e x b) ∧
  ∀ x, e x a → ∃ y, e y a ∧ ∀ z, e z y ↔ e z x ∨ z = x

namespace Basis
variable (h : Basis e ok) (images : Images e ok)
include h images

theorem pair (i : Limit e) : Pairs e := by
  obtain ⟨a,⟨b,hb,empty⟩,s⟩ := i
  obtain ⟨c,hc,k⟩ := s b hb
  have ne : b ≠ c := fun m => empty b (m.symm ▸ (k b).mpr (.inr rfl) : e b b)
  intro x y
  have t := h.converse (h.point b)
  have p := h.join (h.meet t (h.point x)) (h.meet (h.neg t) (h.point y))
  have f : Single (fun u v => b = u ∧ x = v ∨ ¬ b = u ∧ y = v) := by
    rintro u v w (⟨i,rfl⟩|⟨i,rfl⟩) (⟨j,rfl⟩|⟨j,rfl⟩)
    · rfl
    · exact (j i).elim
    · exact (i j).elim
    · rfl
  obtain ⟨d,m⟩ := images p f a
  refine ⟨d,fun u => (m u).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,i|j⟩
    · exact .inl i.2.symm
    exact .inr j.2.symm
  rintro (rfl|rfl)
  · exact ⟨b,hb,.inl ⟨rfl,rfl⟩⟩
  exact ⟨c,hc,.inr ⟨ne,rfl⟩⟩

theorem image {p} (i : ok p) (a : α)
    (f : ∀ x, e x a → ∀ y z, p x y → p x z → y = z) :
    Small e (fun y => ∃ x, e x a ∧ p x y) := by
  have r : ok (fun x _ => e x a) :=
    transport (h.converse (h.comp (h.point a) h.rows)) (by simp)
  obtain ⟨b,k⟩ := images (h.meet r i) (fun x y z j l => f x j.1 y z j.2 l.2) a
  exact ⟨b,fun y => (k y).trans (by simp)⟩

theorem closed_of_limit (i : Limit e) : Closed e ok := by
  have ⟨a,_⟩ := i
  exact h.closed (h.pair images i) a

theorem replacement (i : Limit e) (p : Formula (n + 2)) (v : Fin n → α) (a : α)
    (f : ∀ x, e x a → ∀ y z, p.trueAt e (Fin.cases x (Fin.cases y v)) →
      p.trueAt e (Fin.cases x (Fin.cases z v)) → y = z) :
    Small e (fun y => ∃ x, e x a ∧ p.trueAt e (Fin.cases x (Fin.cases y v))) :=
  h.image images ((h.closed_of_limit images i).represents p v) a f

theorem separation (i : Limit e) (p : Formula (n + 1)) (v : Fin n → α) (a : α) :
    Small e (fun x => e x a ∧ p.trueAt e (Fin.cases x v)) := by
  let w : Fin (n + 1) → α → α := Fin.cases id (fun j _ => v j)
  have j : ∀ k, ok (Graph (w k)) := by
    intro k
    cases k using Fin.cases with
    | zero => exact h.eq
    | succ l => exact h.point (v l)
  have u (x : α) : (fun k => w k x) = Fin.cases x v := by
    funext k
    cases k using Fin.cases <;> rfl
  obtain ⟨b,k⟩ := images (h.meet h.eq ((h.closed_of_limit images i).compile p w j))
    (fun _ _ _ l m => l.1.symm.trans m.1) a
  refine ⟨b,fun x => (k x).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,l,rfl,m⟩
    exact ⟨l,by rwa [u] at m⟩
  rintro ⟨l,m⟩
  exact ⟨x,l,rfl,by rwa [u]⟩

end Basis
end Hstar.Membership.Relations
