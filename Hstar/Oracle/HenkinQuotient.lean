module

public import Hstar.Oracle.HenkinChain
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! # Quotient names by provable equality and descend membership
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
open Filter
variable {n : Nat} {l : List (Formula n)} {x y z : Fin n}

theorem eq_symm (d : Proof l (.eq x y)) : Nonempty (Proof l (.eq y x)) :=
  ⟨.subst (.eq 0 x.succ) d (.refl x)⟩

theorem eq_trans (d : Proof l (.eq x y)) (k : Proof l (.eq y z)) :
    Nonempty (Proof l (.eq x z)) := ⟨.subst (.eq x.succ 0) k d⟩

theorem mem_subst {w : Fin n} (d : Proof l (.eq x y)) (e : Proof l (.eq z w))
    (h : Proof l (.mem x z)) : Nonempty (Proof l (.mem y w)) := by
  have i : Proof l (.mem y z) := .subst (.mem 0 z.succ) d h
  exact ⟨.subst (.mem y.succ 0) e i⟩

namespace Chain
variable (c : Chain)

def Same (x y : Nat) := ∀ᶠ t in atTop, Nonempty (Proof (c.ctx t) (.eq (pos t x) (pos t y)))
def Edge (x y : Nat) := ∀ᶠ t in atTop, Nonempty (Proof (c.ctx t) (.mem (pos t x) (pos t y)))

def equivalence : Setoid Nat where
  r := c.Same
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => ⟨.refl _⟩
    symm := fun h => h.mono fun _ i => eq_symm (Classical.choice i)
    trans := fun h k => (h.and k).mono fun _ i =>
      eq_trans (Classical.choice i.1) (Classical.choice i.2) }

theorem respect {x y z w : Nat} (i : c.Same x y) (j : c.Same z w) (h : c.Edge x z) :
    c.Edge y w :=
  ((i.and j).and h).mono fun _ e =>
    mem_subst (Classical.choice e.1.1) (Classical.choice e.1.2) (Classical.choice e.2)

abbrev Domain := Quotient c.equivalence

def name := Quotient.mk c.equivalence

def relation : c.Domain → c.Domain → Prop :=
  Quotient.lift₂ c.Edge fun _ _ _ _ i j =>
    propext ⟨c.respect i j,c.respect (c.equivalence.iseqv.symm i) (c.equivalence.iseqv.symm j)⟩

theorem eq_iff (x y : Nat) : c.name x = c.name y ↔ c.Same x y :=
  ⟨Quotient.exact,@Quotient.sound Nat c.equivalence x y⟩
end Chain

end Hstar.Membership.Henkin
