module

public import Hstar.Oracle.ClassSchemas

/-! # Standard set theory in the set part of every relational model

The schema variables range over syntax in the metatheory. Parameters
range over all the sets of the structure. Quantification over classes
does not occur in any axiom of the displayed set theory.
-/

@[expose] public section
namespace Hstar.Membership
universe u
variable {α : Type u} {r : α → α → Prop}

/-- Zermelo–Fraenkel set theory with choice, formulated by satisfaction.
Replacement allows a partial function. Choice uses disjoint families. -/
structure ZFC (e : α → α → Prop) : Prop where
  ext : ∀ a b, (∀ x, e x a ↔ e x b) → a = b
  empty : ∃ a, ∀ x, ¬e x a
  pair : ∀ x y, ∃ a, ∀ u, e u a ↔ u = x ∨ u = y
  union : ∀ a, ∃ b, ∀ x, e x b ↔ ∃ y, e y a ∧ e x y
  power : ∀ a, ∃ b, ∀ x, e x b ↔ ∀ y, e y x → e y a
  infinity : ∃ a, (∃ b, e b a ∧ ∀ x, ¬e x b) ∧
    ∀ x, e x a → ∃ y, e y a ∧ ∀ z, e z y ↔ e z x ∨ z = x
  foundation : ∀ a, (∃ x, e x a) → ∃ x, e x a ∧ ∀ y, e y a → ¬e y x
  separation : ∀ {n} (p : Formula (n + 1)) (v : Fin n → α) a,
    ∃ b, ∀ x, e x b ↔ e x a ∧ p.trueAt e (Fin.cases x v)
  replacement : ∀ {n} (p : Formula (n + 2)) (v : Fin n → α) a,
    (∀ x, e x a → ∀ y z, p.trueAt e (Fin.cases x (Fin.cases y v)) →
      p.trueAt e (Fin.cases x (Fin.cases z v)) → y = z) →
    ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ p.trueAt e (Fin.cases x (Fin.cases y v))
  choice : ∀ a, (∀ x, e x a → ∃ u, e u x) →
    (∀ x, e x a → ∀ y, e y a → (∃ z, e z x ∧ e z y) → x = y) →
      ∃ b, ∀ x, e x a → ∃ u, e u x ∧ e u b ∧ ∀ v, e v x → e v b → v = u

namespace Classes

private theorem transversal (h : Choice r) (a : Sets r)
    (i : ∀ x, belongs r x a → ∃ u, belongs r u x)
    (j : ∀ x, belongs r x a → ∀ y, belongs r y a →
      (∃ z, belongs r z x ∧ belongs r z y) → x = y) :
    ∃ b, ∀ x, belongs r x a → ∃ u, belongs r u x ∧ belongs r u b ∧
      ∀ v, belongs r v x → belongs r v b → v = u := by
  have k : ∀ x, r x a.1 → ∃ u, r u x := by
    intro x e
    obtain ⟨u,f⟩ := i ⟨x,a.1,e⟩ e
    exact ⟨u.1,f⟩
  have t : ∀ x, r x a.1 → ∀ y, r y a.1 → (∃ z, r z x ∧ r z y) → x = y := by
    rintro x e y f ⟨z,m,n⟩
    exact congrArg Subtype.val (j ⟨x,a.1,e⟩ e ⟨y,a.1,f⟩ f ⟨⟨z,x,m⟩,m,n⟩)
  obtain ⟨b,s,g⟩ := h _ ⟨a.2,k,t⟩
  refine ⟨⟨b,s⟩,fun x e => ?_⟩
  obtain ⟨u,m,n,l⟩ := g x.1 e
  exact ⟨⟨u,x.1,m⟩,m,n,fun v o p => Subtype.ext (l v.1 o p)⟩

theorem zfc_of_laws (c : Choice r) (h : Laws r) (o : Operations r) :
    ZFC (belongs r) where
  ext a b i := by
    refine Subtype.ext (h.ext _ _ (fun x => ⟨?_,?_⟩))
    · intro k
      exact (i ⟨x,a.1,k⟩).mp k
    · intro k
      exact (i ⟨x,b.1,k⟩).mpr k
  empty := by
    obtain ⟨a,_,⟨x,i,j⟩,_⟩ := o.limit
    exact ⟨⟨x,a,i⟩,fun y => j y.1⟩
  pair x y := by
    obtain ⟨a,s,k⟩ := h.pair _ _ ⟨x.2,y.2⟩
    exact ⟨⟨a,s⟩,fun u => (k _).trans
      (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)⟩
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
  infinity := by
    obtain ⟨a,s,⟨e,i,j⟩,k⟩ := o.limit
    refine ⟨⟨a,s⟩,⟨⟨e,a,i⟩,i,fun z => j z.1⟩,fun x l => ?_⟩
    obtain ⟨y,m,t⟩ := k x.1 l
    exact ⟨⟨y,a,m⟩,m,fun z => (t z.1).trans
      (or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩)⟩
  foundation := by
    rintro a ⟨x,i⟩
    obtain ⟨y,j,k⟩ := h.foundation a.1 ⟨x.1,i⟩
    exact ⟨⟨y,a.1,j⟩,j,fun z => k z.1⟩
  separation := o.separation
  replacement := o.replacement
  choice := transversal c

theorem zfc (h : models r relational) : ZFC (belongs r) := by
  obtain ⟨⟨c,i⟩,j⟩ := (relational_iff r).mp h
  exact zfc_of_laws c i j

end Classes
end Hstar.Membership
