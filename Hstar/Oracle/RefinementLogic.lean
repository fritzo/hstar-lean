module

public import Hstar.Oracle.ProgramBeta
public import Hstar.Oracle.Refinement

/-! # Logical operations derived from the apartness type

Complement uses partial application of pairing. Intersection excludes
a common match with the proposed member. Restricted quantification is
a change of argument before ordinary function space.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr

def compl (a : Ty) := pull .pair (a ⇛ apart)

def equal (f g : Term) := pull (push f g) apart.compl

def void := pull (push I I) apart
def any := void.compl

def compareBoth :=
  let e := second ◆ second
  U ▹ (U ▹ push (push (first ◆ second) first) (push e e))

def both (a c : Ty) := (pull compareBoth (a ⇛ c ⇛ apart)).compl

def every (a c : Ty) := pull (U ▹ I) (a ⇛ c)

variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem pair_iff (x y : A) : Has o apart (couple o x y) ↔ x ≠ y := by
  rw [Has,m.couple_first d,m.couple_second d]

theorem compl_iff (a : Ty) (x : A) : Has o (a.compl) x ↔ ¬ Has o a x := by
  change (∀ y, Has o a y → Has o apart (couple o x y)) ↔ _
  simp only [pair_iff m d]
  exact ⟨fun h i => h x i rfl,fun h y i e => h (e.symm ▸ i)⟩

theorem equal_iff (f g : Term) (x : A) :
    Has o (equal f g) x ↔ o.post f x = o.post g x := by
  rw [equal,Has,compl_iff m d,m.push_at,pair_iff m d,not_ne_iff]

theorem empty (x : A) : ¬ Has o void x := by
  rw [void,Has,m.push_at,pair_iff m d]
  exact fun h => h rfl

theorem universal (x : A) : Has o any x := (compl_iff m d _ _).mpr (empty m d _)

theorem compare_at (x y z : A) : o.ap (o.ap (o.post compareBoth x) y) z =
    couple o (couple o y z) (couple o x x) := by
  simp only [compareBoth,m.beta d,m.push_at,m.dot,m.couple_first d,m.couple_second d]

theorem same_pair {x y z w : A} :
    couple o x y = couple o z w ↔ x = z ∧ y = w := by
  constructor
  · intro e
    exact ⟨by rw [← m.couple_first d x y,e,m.couple_first d],
      by rw [← m.couple_second d x y,e,m.couple_second d]⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem both_iff (a c : Ty) (x : A) : Has o (a.both c) x ↔ Has o a x ∧ Has o c x := by
  rw [both,compl_iff m d,Has,Has]
  change (¬∀ y, Has o a y → ∀ z, Has o c z → Has o apart (o.ap (o.ap (o.post compareBoth x) y) z)) ↔ _
  simp only [compare_at m d,pair_iff m d,same_pair m d,ne_eq]
  constructor
  · intro h
    by_contra i
    exact h (by rintro _ u _ v ⟨rfl,rfl⟩; exact i ⟨u,v⟩)
  exact fun h k => k x h.1 x h.2 ⟨rfl,rfl⟩

theorem every_iff (a c : Ty) (x : A) :
    Has o (a.every c) x ↔ ∀ y, Has o a y → Has o c (couple o y x) := by
  rw [every,Has,Has]
  simp only [m.beta d,m.identity]

theorem all_iff (a : Ty) (x : A) :
    Has o (any.every a) x ↔ ∀ y, Has o a (couple o y x) := by
  rw [every_iff m d]
  exact ⟨fun h y => h y (universal m d y),fun h y _ => h y⟩

end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
