module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.CompletedOrder

/-! # Synchronous interpretation on a product of two completed algebras
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Shallow.Basis (concrete)
local notation "K" => embed (Algebra.denote Term.k)

abbrev Two := Bool → Completion

def act (f : Completion) (e : Two) : Two := fun i => app f (e i)
def call (f e : Two) : Two := fun i => app (f i) (e i)
def mk (x y : Two) : Two := fun i => pair (x i) (y i)

theorem const_inj {x y : Two} (e : act K x = act K y) : x = y :=
  funext fun i => Cut.Sections.const_inj (congrFun e i)

theorem const_ne_pair (a b c : Two) : act K a ≠ mk b c :=
  fun e => Cut.Sections.const_ne_pair _ _ _ (congrFun e false)

theorem pair_eq {a b c d : Two} : mk a b = mk c d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    have h (i : Bool) : a i = c i ∧ b i = d i :=
      Cut.OpenModel.pair_eq.mp (congrFun e i)
    exact ⟨funext fun i => (h i).1,funext fun i => (h i).2⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem hd_pair (x y : Two) : act concrete.hd (mk x y) = x :=
  funext fun _ => Shallow.Basis.hd_pair _ _

theorem tl_pair (x y : Two) : act concrete.tl (mk x y) = y :=
  funext fun _ => Shallow.Basis.tl_pair _ _

theorem push_at (p q : Completion) (e : Two) :
    act (concrete.push p q) e = mk (act p e) (act q e) :=
  funext fun _ => Shallow.Basis.push_at _ _ _

theorem atom_at (p q : Completion) (e : Two) :
    act (concrete.atom p q) e = act K (mk (act p e) (act q e)) :=
  funext fun _ => Shallow.Basis.atom_at _ _ _

theorem dot_at (p q : Completion) (e : Two) :
    act (concrete.dot p q) e = act p (act q e) :=
  funext fun _ => comp_apply _ _ _

def under (p : Completion) (e : Two) : Two := fun i => app (app concrete.unc p) (e i)

theorem all_at (p : Completion) (e : Two) :
    act (concrete.all p) e = act K (act K (under p e)) :=
  funext fun _ => Shallow.Basis.all_at _ _

theorem body_at (p : Completion) (e x : Two) :
    call (under p e) x = act p (mk x e) :=
  funext fun _ => Cut.OpenModel.body_at _ _ _

/-- A value has a meaning when its shape and all required subvalues decode. -/
inductive Decodes : Two → Prop → Prop where
  | atom (x y : Two) : Decodes (act K (mk x y)) (x = y)
  | meet {a b : Two} {P Q : Prop} :
      Decodes a P → Decodes b Q → Decodes (mk a b) (P ∧ Q)
  | reject {f : Two} {P : Two → Prop} :
      (∀ x, Decodes (call f x) (P x)) → Decodes (act K (act K f)) (∀ x, ¬ P x)

variable {a b f e : Two} {p q : Completion} {P Q R : Prop}

theorem Decodes.of_atom (d : Decodes (act K (mk a b)) R) : R = (a = b) := by
  generalize h : act K (mk a b) = v at d
  cases d with
  | atom _ _ =>
    obtain ⟨rfl,rfl⟩ := pair_eq.mp (const_inj h)
    rfl
  | meet => exact (const_ne_pair _ _ _ h).elim
  | reject => exact (const_ne_pair _ _ _ (const_inj h).symm).elim

theorem Decodes.of_pair (d : Decodes (mk a b) R) :
    ∃ P Q, Decodes a P ∧ Decodes b Q ∧ R = (P ∧ Q) := by
  generalize h : mk a b = v at d
  cases d with
  | atom | reject => exact (const_ne_pair _ _ _ h.symm).elim
  | meet i j =>
    obtain ⟨rfl,rfl⟩ := pair_eq.mp h
    exact ⟨_,_,i,j,rfl⟩

theorem Decodes.of_reject (d : Decodes (act K (act K f)) R) :
    ∃ P : Two → Prop, (∀ x, Decodes (call f x) (P x)) ∧ R = (∀ x, ¬ P x) := by
  generalize h : act K (act K f) = v at d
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
    exact congrArg (fun t : Two → Prop => ∀ x, ¬ t x) (funext fun x => i x (m x))

theorem decodes_atom (p q : Completion) (e : Two) :
    Decodes (act (concrete.atom p q) e) (act p e = act q e) := by
  rw [atom_at]
  exact .atom _ _

theorem decodes_atom_iff :
    Decodes (act (concrete.atom p q) e) R ↔ R = (act p e = act q e) :=
  ⟨fun d => d.unique (decodes_atom ..),fun h => h.symm ▸ decodes_atom ..⟩

theorem decodes_push (i : Decodes (act p e) P) (j : Decodes (act q e) Q) :
    Decodes (act (concrete.push p q) e) (P ∧ Q) := by
  rw [push_at]
  exact .meet i j

theorem decodes_push_iff :
    Decodes (act (concrete.push p q) e) R ↔
      ∃ P Q, Decodes (act p e) P ∧ Decodes (act q e) Q ∧ R = (P ∧ Q) := by
  rw [push_at]
  exact ⟨Decodes.of_pair,by rintro ⟨_,_,i,j,rfl⟩; exact .meet i j⟩

theorem decodes_all {F : Two → Prop}
    (i : ∀ x, Decodes (act q (mk x e)) (F x)) :
    Decodes (act (concrete.all q) e) (∀ x, ¬ F x) := by
  rw [all_at]
  exact .reject fun x => by rw [body_at]; exact i x

theorem decodes_all_iff :
    Decodes (act (concrete.all q) e) R ↔
      ∃ F : Two → Prop, (∀ x, Decodes (act q (mk x e)) (F x)) ∧ R = (∀ x, ¬ F x) := by
  constructor
  · intro d
    rw [all_at] at d
    obtain ⟨F,i,rfl⟩ := d.of_reject
    exact ⟨F,fun x => by simpa only [body_at] using i x,rfl⟩
  rintro ⟨F,i,rfl⟩
  exact decodes_all i


theorem decodes_dot_iff :
    Decodes (act (concrete.dot p q) e) P ↔ Decodes (act p (act q e)) P := by
  rw [dot_at]
end Twin

end Hstar.Observation.Completion.Reflection
