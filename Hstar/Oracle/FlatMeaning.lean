module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.CompletedOrder

/-! # Equality, conjunction and rejection on completed programs

The three disjoint output shapes determine a proposition without an
external rank. Rejection reads the body only on paired environments.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Flat
open Shallow.Basis (concrete atom_at push_at all_at)
open Cut.Sections (const_inj const_ne_pair)
open Cut.OpenModel (pair_eq body_at)
local notation "K" => embed (Algebra.denote Term.k)

/-- A value has a meaning when its shape and all required subvalues decode. -/
inductive Decodes : Completion → Prop → Prop where
  | atom (x y : Completion) : Decodes (app K (pair x y)) (x = y)
  | meet {a b : Completion} {P Q : Prop} :
      Decodes a P → Decodes b Q → Decodes (pair a b) (P ∧ Q)
  | reject {f : Completion} {P : Completion → Prop} :
      (∀ x, Decodes (app f x) (P x)) → Decodes (app K (app K f)) (∀ x, ¬ P x)

/-- No value in any one output shape belongs to either other shape. -/
theorem disjoint (a b c d f : Completion) :
    app K (pair a b) ≠ pair c d ∧
    app K (pair a b) ≠ app K (app K f) ∧
    pair c d ≠ app K (app K f) :=
  ⟨const_ne_pair _ _ _,fun h => const_ne_pair _ _ _ (const_inj h).symm,
    (const_ne_pair _ _ _).symm⟩

variable {a b f p q e : Completion} {P Q R : Prop}

theorem Decodes.of_atom (d : Decodes (app K (pair a b)) R) : R = (a = b) := by
  generalize h : app K (pair a b) = v at d
  cases d with
  | atom _ _ =>
    obtain ⟨rfl,rfl⟩ := pair_eq.mp (const_inj h)
    rfl
  | meet => exact (const_ne_pair _ _ _ h).elim
  | reject => exact (const_ne_pair _ _ _ (const_inj h).symm).elim

theorem Decodes.of_pair (d : Decodes (pair a b) R) :
    ∃ P Q, Decodes a P ∧ Decodes b Q ∧ R = (P ∧ Q) := by
  generalize h : pair a b = v at d
  cases d with
  | atom | reject => exact (const_ne_pair _ _ _ h.symm).elim
  | meet i j =>
    obtain ⟨rfl,rfl⟩ := pair_eq.mp h
    exact ⟨_,_,i,j,rfl⟩

theorem Decodes.of_reject (d : Decodes (app K (app K f)) R) :
    ∃ P : Completion → Prop, (∀ x, Decodes (app f x) (P x)) ∧ R = (∀ x, ¬ P x) := by
  generalize h : app K (app K f) = v at d
  cases d with
  | atom => exact (const_ne_pair _ _ _ (const_inj h)).elim
  | meet => exact (const_ne_pair _ _ _ h).elim
  | reject i =>
    obtain rfl := const_inj (const_inj h)
    exact ⟨_,i,rfl⟩

theorem Decodes.unique (d : Decodes a P) (u : Decodes a Q) : P = Q := by
  induction d generalizing Q with
  | atom _ _ => exact u.of_atom.symm
  | meet _ _ i j =>
    obtain ⟨_,_,m,n,rfl⟩ := u.of_pair
    rw [i m,j n]
  | reject _ i =>
    obtain ⟨_,m,rfl⟩ := u.of_reject
    exact congrArg (fun t : Completion → Prop => ∀ x, ¬ t x) (funext fun x => i x (m x))

theorem decodes_atom (p q e : Completion) :
    Decodes (app (concrete.atom p q) e) (app p e = app q e) := by
  rw [atom_at]
  exact .atom _ _

theorem decodes_atom_iff :
    Decodes (app (concrete.atom p q) e) R ↔ R = (app p e = app q e) :=
  ⟨fun d => d.unique (decodes_atom ..),fun h => h.symm ▸ decodes_atom ..⟩

theorem decodes_push (i : Decodes (app p e) P) (j : Decodes (app q e) Q) :
    Decodes (app (concrete.push p q) e) (P ∧ Q) := by
  rw [push_at]
  exact .meet i j

theorem decodes_push_iff :
    Decodes (app (concrete.push p q) e) R ↔
      ∃ P Q, Decodes (app p e) P ∧ Decodes (app q e) Q ∧ R = (P ∧ Q) := by
  rw [push_at]
  exact ⟨Decodes.of_pair,by rintro ⟨_,_,i,j,rfl⟩; exact .meet i j⟩

theorem decodes_all {F : Completion → Prop}
    (i : ∀ x, Decodes (app q (pair x e)) (F x)) :
    Decodes (app (concrete.all q) e) (∀ x, ¬ F x) := by
  rw [all_at]
  exact .reject fun x => by rw [body_at]; exact i x

theorem decodes_all_iff :
    Decodes (app (concrete.all q) e) R ↔
      ∃ F : Completion → Prop, (∀ x, Decodes (app q (pair x e)) (F x)) ∧ R = (∀ x, ¬ F x) := by
  constructor
  · intro d
    rw [all_at] at d
    obtain ⟨F,i,rfl⟩ := d.of_reject
    exact ⟨F,fun x => by simpa only [body_at] using i x,rfl⟩
  rintro ⟨F,i,rfl⟩
  exact decodes_all i

theorem decodes_dot_iff :
    Decodes (app (concrete.dot p q) e) P ↔ Decodes (app p (app q e)) P := by
  change Decodes (app (comp p q) e) P ↔ _
  rw [comp_apply]

end Hstar.Observation.Completion.Reflection.Flat
