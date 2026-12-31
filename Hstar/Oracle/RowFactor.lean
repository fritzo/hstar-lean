module

public import Hstar.Oracle.SmallImages
public import Mathlib.Order.Defs.Prop

/-! # Smallness as factorization through a single relation

The membership relation E faces from containers to elements. A family of
rows R is small exactly when R = G ; E for a total map G. Extensionality
makes this factor unique. It is a named relation whenever R is.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u
variable {α : Type u}

def mul (p q : Rel α) : Rel α := fun x y => ∃ z, p x z ∧ q z y
def rev (p : Rel α) : Rel α := fun x y => p y x
def AddRows (p q : Rel α) : Rel α := fun x y => p x y ∨ q x y
def TopRows : Rel α := fun _ _ => True
def EmptyRows : Rel α := fun _ _ => False
def Const (a : α) : Rel α := fun _ y => a = y

local infixr:75 " ⋆ " => mul

def Total (r : Rel α) := ∀ x, ∃ y, r x y
def Mapping (r : Rel α) := Single r ∧ Total r
def Factors (ok : Rel α → Prop) (E r : Rel α) :=
  ∃ f, ok f ∧ Mapping f ∧ f ⋆ E = r

/-- The residual orders rows by reverse inclusion. -/
def contains (p q : Rel α) : Rel α := fun x y => ∀ z, q y z → p x z
def matchRows (p q : Rel α) : Rel α := fun x y => ∀ z, p x z ↔ q y z

variable {e r s t f g : Rel α} {ok : Rel α → Prop}

theorem same {p q : Rel α} (h : ∀ a b, p a b ↔ q a b) : p = q :=
  funext fun a => funext fun b => propext (h a b)

theorem assoc (r s t : Rel α) : (r ⋆ s) ⋆ t = r ⋆ s ⋆ t := by
  apply same
  intro a b
  exact ⟨by rintro ⟨z,⟨y,i,j⟩,k⟩; exact ⟨y,i,z,j,k⟩,
    by rintro ⟨y,i,z,j,k⟩; exact ⟨z,⟨y,i,j⟩,k⟩⟩

theorem single_iff : Single r ↔ rev r ⋆ r ≤ Eq :=
  ⟨by rintro h _ _ ⟨x,i,j⟩; exact h x _ _ i j,fun h x _ _ i j => h _ _ ⟨x,i,j⟩⟩

theorem total_iff : Total r ↔ Eq ≤ r ⋆ rev r := by
  constructor
  · rintro h x _ rfl
    obtain ⟨y,j⟩ := h x
    exact ⟨y,j,j⟩
  intro h x
  obtain ⟨y,j,_⟩ := h x x rfl
  exact ⟨y,j⟩

theorem Mapping.mul (a : Mapping f) (b : Mapping g) : Mapping (f ⋆ g) := by
  constructor
  · rintro x y z ⟨u,i,k⟩ ⟨v,j,l⟩
    obtain rfl := a.1 _ _ _ i j
    exact b.1 _ _ _ k l
  intro x
  obtain ⟨y,i⟩ := a.2 x
  obtain ⟨z,j⟩ := b.2 y
  exact ⟨z,y,i,j⟩

theorem Mapping.eval (a : Mapping f) {x y} (i : f x y) (r : Rel α) (z : α) :
    (f ⋆ r) x z ↔ r y z := by
  refine ⟨?_,fun k => ⟨_,i,k⟩⟩
  rintro ⟨w,j,k⟩
  exact a.1 _ _ _ j i ▸ k

theorem const_map (a : α) : Mapping (Const a) :=
  ⟨fun _ _ _ i j => Eq.trans (Eq.symm i) j,fun _ => ⟨a,rfl⟩⟩

theorem contains_eq (p q : Rel α) :
    contains p q = fun x y => ¬ mul (fun i k => ¬p i k) (rev q) x y := by
  apply same
  intro x y
  exact ⟨by rintro h ⟨z,i,j⟩; exact i (h z j),
    fun h z j => Classical.byContradiction fun i => h ⟨z,i,j⟩⟩

namespace Basis
variable (h : Basis e ok)
include h

theorem contains_ok (i : ok r) (j : ok s) : ok (contains r s) := by
  rw [contains_eq]
  exact h.neg (h.cross (h.neg i) j)

theorem match_ok (i : ok r) (j : ok s) : ok (matchRows r s) :=
  transport (h.meet (h.contains_ok i j) (h.converse (h.contains_ok j i)))
    fun _ _ => ⟨fun k _ => ⟨k.2 _,k.1 _⟩,fun k => ⟨fun z => (k z).mpr,fun z => (k z).mp⟩⟩

theorem match_unique (p : Rel α) : Single (matchRows p (rev e)) :=
  fun _ _ _ i j => h.ext _ _ fun z => (i z).symm.trans (j z)

theorem factor (i : ok r) :
    Factors ok (rev e) r ↔ ∀ x, Small e (r x) := by
  constructor
  · rintro ⟨f,_,m,rfl⟩ x
    obtain ⟨y,j⟩ := m.2 x
    exact ⟨y,fun z => (m.eval j (rev e) z).symm⟩
  intro k
  have a : Mapping (matchRows r (rev e)) := by
    refine ⟨h.match_unique _,fun x => ?_⟩
    obtain ⟨y,j⟩ := k x
    exact ⟨y,fun z => (j z).symm⟩
  refine ⟨_,h.match_ok i h.rows,a,same fun x y => ?_⟩
  obtain ⟨z,j⟩ := a.2 x
  exact (a.eval j (rev e) y).trans (j y).symm

theorem cancel (a : Mapping f) (b : Mapping g) (i : f ⋆ rev e = g ⋆ rev e) : f = g := by
  have align {x y z} (j : f x y) (k : g x z) : y = z := by
    apply h.ext
    intro u
    exact (a.eval j (rev e) u).symm.trans (i ▸ b.eval k (rev e) u)
  apply same
  intro x y
  obtain ⟨v,j⟩ := a.2 x
  obtain ⟨w,k⟩ := b.2 x
  exact ⟨fun t => (align t k).symm ▸ k,fun t => align j t ▸ j⟩

theorem images_iff :
    Images e ok ↔ ∀ r, ok r → Single r → Factors ok (rev e) (rev e ⋆ r) := by
  constructor
  · exact fun k r i j => (h.factor (h.comp h.rows i)).mpr (k i j)
  exact fun k _ i j => (h.factor (h.comp h.rows i)).mp (k _ i j)

end Basis
end Hstar.Membership.Relations
