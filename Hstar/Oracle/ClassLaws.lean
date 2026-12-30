module

public import Hstar.Oracle.ClassAxioms
public import Hstar.Oracle.MembershipModels

/-! # Reading the finite class axioms on a binary relation

The equivalence checks the binders, variable positions and scopes of
the concrete sentences against a separate mathematical statement.
-/

@[expose] public section
namespace Hstar.Membership.Classes

universe u
variable {α : Type u} (r : α → α → Prop)

def IsSet (x : α) := ∃ y, r x y
def Sub (x y : α) := ∀ z, r z x → r z y
def UnionMem (a z : α) := ∃ y, r y a ∧ r z y
def Covers (a x : α) := ∀ z, r z x → UnionMem r a z
def Has (a : α) (p : α → Prop) := ∀ x, r x a ↔ p x
def ClassOf (p : α → Prop) := ∃ a, Has r a p
def SetOf (p : α → Prop) := ∃ a, IsSet r a ∧ Has r a p
def Pair (z x y : α) := Has r z (fun a => a = x ∨ a = y)
def Inter (z x y : α) := Has r z (fun a => r a x ∧ r a y)
def Union (z x : α) := Has r z (UnionMem r x)

def Choice :=
  ∀ a, IsSet r a ∧ (∀ x, r x a → ∃ u, r u x) ∧
    (∀ x, r x a → ∀ y, r y a → (∃ z, r z x ∧ r z y) → x = y) →
      ∃ b, IsSet r b ∧ ∀ x, r x a →
        ∃ u, r u x ∧ r u b ∧ ∀ v, r v x → r v b → v = u

structure Laws : Prop where
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  pair : ∀ a b, IsSet r a ∧ IsSet r b → SetOf r (fun x => x = a ∨ x = b)
  union : ∀ a, IsSet r a → SetOf r (UnionMem r a)
  power : ∀ a, IsSet r a → SetOf r (fun x => Sub r x a)
  infinity : ∃ a, IsSet r a ∧ (∃ x, r x a) ∧ ∀ x, r x a → ∃ y, r y a ∧ r x y
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y a → ¬r y x
  compl : ∀ a, ClassOf r (fun x => IsSet r x ∧ ¬r x a)
  join : ∀ a b, ClassOf r (fun x => r x a ∨ r x b)
  classUnion : ∀ a, ClassOf r (UnionMem r a)
  pairs : ∀ a b, ClassOf r (fun z => ∃ x, r x a ∧ ∃ y, r y b ∧ Pair r z x y)
  unions : ∀ a, ClassOf r (fun z => ∃ x, r x a ∧ Union r z x)
  inters : ∀ a b, ClassOf r (fun z => ∃ x, r x a ∧ ∃ y, r y b ∧ Inter r z x y)
  inverse : ∀ a, ClassOf r (fun z => ∃ x, r x a ∧ Union r x z)
  epsilon : ClassOf r (fun z => ∃ x y, r x y ∧ Pair r z x y)
  capture : ∀ a x, IsSet r x ∧ Covers r a x → ∃ b, IsSet r b ∧ Sub r b a ∧ Covers r b x

theorem base_iff : models r base ↔ Laws r := by
  simp only [models,base,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  intro h
  exact ⟨h.ext,h.pair,h.union,h.power,h.infinity,h.foundation,h.compl,h.join,
    h.classUnion,h.pairs,h.unions,h.inters,h.inverse,h.epsilon,h.capture⟩

theorem withChoice_iff : models r withChoice ↔ Choice r ∧ Laws r := by
  rw [← base_iff]
  change (∀ p ∈ choice :: base, holds r p) ↔ holds r choice ∧ models r base
  simp only [models,List.mem_cons,forall_eq_or_imp]

end Hstar.Membership.Classes
