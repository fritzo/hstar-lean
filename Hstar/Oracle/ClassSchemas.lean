module

public import Hstar.Oracle.ClassOps
public import Hstar.Oracle.MembershipRelations

/-! # Separation and replacement from finitely many class operations

Every model of the finite list admits every standard formula instance,
with arbitrary set parameters and with quantifiers restricted to sets.
-/

@[expose] public section
namespace Hstar.Membership.Classes
open Relations
universe u
variable {α : Type u} (r : Rel α)

abbrev Sets := {x // IsSet r x}
def belongs (a b : Sets r) := r a.1 b.1
def Named (p : Rel (Sets r)) :=
  ∃ c, ∀ x y : Sets r, Hit r c x.1 y.1 ↔ p x y

variable {r} {n : Nat}

private theorem graph {a : α} (i : Functional r a) :
    ∃ f : Sets r → Sets r, ∀ x y : Sets r, Hit r a x.1 y.1 ↔ f x = y := by
  have k (x : Sets r) : ∃ y : Sets r, ∀ z : Sets r, Hit r a x.1 z.1 ↔ y = z := by
    obtain ⟨y,s,j,l⟩ := i x.1 x.2
    refine ⟨⟨y,s⟩,fun z => ⟨fun e => Subtype.ext (l _ z.2 e).symm,?_⟩⟩
    rintro rfl
    exact j
  exact ⟨fun x => (k x).choose,fun x => (k x).choose_spec⟩

theorem Operations.closed (h : Operations r) : Closed (belongs r) (Named r) where
  eq := by
    obtain ⟨a,i⟩ := h.eq
    exact ⟨a,fun x y => (i _ x.2 _ y.2).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩
  mem := by
    obtain ⟨a,i⟩ := h.mem
    exact ⟨a,fun x y => i _ x.2 _ y.2⟩
  constant x := by
    obtain ⟨a,i⟩ := h.constant _ x.2
    exact ⟨a,fun z y => (i _ z.2 _ y.2).trans ⟨Subtype.ext,congrArg Subtype.val⟩⟩
  neg := by
    rintro _ ⟨a,i⟩
    obtain ⟨b,j⟩ := h.neg a
    exact ⟨b,fun x y => (j _ x.2 _ y.2).trans (not_congr (i x y))⟩
  converse := by
    rintro _ ⟨a,i⟩
    obtain ⟨b,j⟩ := h.converse a
    exact ⟨b,fun x y => (j _ x.2 _ y.2).trans (i y x)⟩
  meet := by
    rintro _ _ ⟨a,i⟩ ⟨b,j⟩
    obtain ⟨c,k⟩ := h.meet a b
    exact ⟨c,fun x y => (k _ x.2 _ y.2).trans (and_congr (i x y) (j x y))⟩
  comp := by
    rintro _ _ ⟨a,i⟩ ⟨b,j⟩
    obtain ⟨c,k⟩ := h.comp a b
    refine ⟨c,fun x y => (k _ x.2 _ y.2).trans ⟨?_,?_⟩⟩
    · rintro ⟨z,s,e,d⟩
      exact ⟨⟨z,s⟩,(i _ _).mp e,(j _ _).mp d⟩
    rintro ⟨z,e,d⟩
    exact ⟨z.1,z.2,(i _ _).mpr e,(j _ _).mpr d⟩
  split := by
    obtain ⟨a,b,i,j,k⟩ := h.split
    obtain ⟨l,u⟩ := graph i
    obtain ⟨t,v⟩ := graph j
    refine ⟨l,t,⟨a,u⟩,⟨b,v⟩,fun x y => ?_⟩
    obtain ⟨z,s,e,d⟩ := k _ x.2 _ y.2
    exact ⟨⟨z,s⟩,(u _ _).mp e,(v _ _).mp d⟩

namespace Operations
variable (h : Operations r)
include h

theorem image {p : Rel (Sets r)} (k : Named r p) (a : Sets r)
    (f : ∀ x, belongs r x a → ∀ y z, p x y → p x z → y = z) :
    ∃ b, ∀ y, belongs r y b ↔ ∃ x, belongs r x a ∧ p x y := by
  obtain ⟨c,i⟩ := k
  have g : ∀ x, r x a.1 → ∀ y, IsSet r y → ∀ z, IsSet r z →
      Hit r c x y ∧ Hit r c x z → y = z := by
    rintro x j y t z u ⟨k,l⟩
    exact congrArg Subtype.val (f ⟨x,a.1,j⟩ j ⟨y,t⟩ ⟨z,u⟩ ((i _ _).mp k) ((i _ _).mp l))
  obtain ⟨b,s,j⟩ := h.images c _ a.2 g
  refine ⟨⟨b,s⟩,fun y => (j _ y.2).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,t,k⟩
    exact ⟨⟨x,a.1,t⟩,t,(i _ _).mp k⟩
  rintro ⟨x,t,k⟩
  exact ⟨x.1,t,(i _ _).mpr k⟩

theorem replacement (p : Formula (n + 2)) (v : Fin n → Sets r) (a : Sets r)
    (f : ∀ x, belongs r x a → ∀ y z, p.trueAt (belongs r) (Fin.cases x (Fin.cases y v)) →
      p.trueAt (belongs r) (Fin.cases x (Fin.cases z v)) → y = z) :
    ∃ b, ∀ y, belongs r y b ↔ ∃ x, belongs r x a ∧
      p.trueAt (belongs r) (Fin.cases x (Fin.cases y v)) :=
  h.image (h.closed.represents p v) a f

theorem separation (p : Formula (n + 1)) (v : Fin n → Sets r) (a : Sets r) :
    ∃ b, ∀ x, belongs r x b ↔ belongs r x a ∧ p.trueAt (belongs r) (Fin.cases x v) := by
  let w : Fin (n + 1) → Sets r → Sets r := Fin.cases id (fun j _ => v j)
  have i : ∀ j, Named r (Graph (w j)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact h.closed.eq
    | succ j => exact h.closed.constant (v j)
  have e (x : Sets r) : (fun j => w j x) = Fin.cases x v := by
    funext j
    cases j using Fin.cases <;> rfl
  obtain ⟨b,hb⟩ := h.image (h.closed.meet h.closed.eq (h.closed.compile p w i)) a
    (fun _ _ _ _ j k => j.1.symm.trans k.1)
  refine ⟨b,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨z,k,rfl,m⟩
    rw [e] at m
    exact ⟨k,m⟩
  rintro ⟨k,m⟩
  exact ⟨x,k,rfl,by rw [e]; exact m⟩

end Operations
end Hstar.Membership.Classes
