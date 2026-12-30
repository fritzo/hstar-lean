module

public import Hstar.Oracle.FlatMeaning

/-! # Decoding and truth at arbitrary environments

Well-formedness records existence of a meaning. Truth also requires
that meaning to hold. For a rejection only the paired inputs matter.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Flat
open Shallow.Basis (concrete tl_pair)
variable {p q e : Completion} {P : Prop}

def Form (p : Completion) := ∀ e, ∃ P, Decodes (app p e) P
def Holds (p e : Completion) := ∃ P, Decodes (app p e) P ∧ P

theorem Decodes.holds (d : Decodes (app p e) P) : Holds p e ↔ P := by
  constructor
  · rintro ⟨_,i,h⟩
    exact i.unique d ▸ h
  exact fun h => ⟨_,d,h⟩

theorem holds_dot (p q e : Completion) :
    Holds (concrete.dot p q) e ↔ Holds p (app q e) := by
  simp only [Holds,decodes_dot_iff]

theorem Form.pull (h : Form p) (q : Completion) : Form (concrete.dot p q) := by
  intro e
  obtain ⟨_,d⟩ := h (app q e)
  exact ⟨_,decodes_dot_iff.mpr d⟩

theorem Form.atom (p q : Completion) : Form (concrete.atom p q) :=
  fun e => ⟨_,decodes_atom p q e⟩

theorem holds_atom (p q e : Completion) :
    Holds (concrete.atom p q) e ↔ app p e = app q e :=
  (decodes_atom p q e).holds

theorem Form.push (i : Form p) (j : Form q) : Form (concrete.push p q) := by
  intro e
  obtain ⟨_,u⟩ := i e
  obtain ⟨_,v⟩ := j e
  exact ⟨_,decodes_push u v⟩

theorem form_push_iff : Form (concrete.push p q) ↔ Form p ∧ Form q := by
  refine ⟨fun i => ?_,fun h => h.1.push h.2⟩
  have both (e : Completion) : (∃ P, Decodes (app p e) P) ∧ (∃ Q, Decodes (app q e) Q) := by
    obtain ⟨_,d⟩ := i e
    obtain ⟨_,_,m,n,_⟩ := decodes_push_iff.mp d
    exact ⟨⟨_,m⟩,⟨_,n⟩⟩
  exact ⟨fun e => (both e).1,fun e => (both e).2⟩

theorem holds_push (p q e : Completion) :
    Holds (concrete.push p q) e ↔ Holds p e ∧ Holds q e := by
  constructor
  · rintro ⟨_,d,h⟩
    obtain ⟨_,_,i,j,rfl⟩ := decodes_push_iff.mp d
    exact ⟨⟨_,i,h.1⟩,⟨_,j,h.2⟩⟩
  rintro ⟨⟨_,i,m⟩,⟨_,j,n⟩⟩
  exact ⟨_,decodes_push i j,m,n⟩

theorem form_all_iff :
    Form (concrete.all q) ↔ ∀ x e, ∃ P, Decodes (app q (pair x e)) P := by
  constructor
  · intro h x e
    obtain ⟨_,d⟩ := h e
    obtain ⟨_,i,_⟩ := decodes_all_iff.mp d
    exact ⟨_,i x⟩
  intro h e
  refine ⟨_,decodes_all (F := fun x => Holds q (pair x e)) ?_⟩
  intro x
  obtain ⟨P, d⟩ := h x e
  rw [propext d.holds]
  exact d

theorem Form.all (h : Form q) : Form (concrete.all q) :=
  form_all_iff.mpr fun x e => h (pair x e)

theorem holds_all_iff :
    Holds (concrete.all q) e ↔ ∀ x, ∃ P, Decodes (app q (pair x e)) P ∧ ¬ P := by
  constructor
  · rintro ⟨_,d,h⟩ x
    obtain ⟨_,i,rfl⟩ := decodes_all_iff.mp d
    exact ⟨_,i x,h x⟩
  intro h
  refine ⟨_,decodes_all (F := fun _ => False) ?_,fun _ h => h⟩
  intro x
  obtain ⟨P, d, n⟩ := h x
  rw [← propext (iff_false_intro n)]
  exact d

theorem holds_all (h : Form (concrete.all q)) (e : Completion) :
    Holds (concrete.all q) e ↔ ∀ x, ¬ Holds q (pair x e) := by
  rw [holds_all_iff]
  refine forall_congr' fun x => ?_
  obtain ⟨P,d⟩ := form_all_iff.mp h x e
  constructor
  · rintro ⟨_,i,n⟩
    exact mt i.holds.mp n
  exact fun n => ⟨P,d,mt d.holds.mpr n⟩

theorem decodes_neg (d : Decodes (app q e) P) :
    Decodes (app (concrete.all (concrete.dot q concrete.tl)) e) (¬ P) := by
  have i (x : Completion) : Decodes (app (concrete.dot q concrete.tl) (pair x e)) P := by
    rw [decodes_dot_iff,tl_pair]
    exact d
  have k : (∀ _ : Completion, ¬ P) = (¬ P) := propext ⟨fun m => m e,fun m _ => m⟩
  rw [← k]
  exact decodes_all (F := fun _ => P) i

theorem decodes_neg_iff :
    Decodes (app (concrete.all (concrete.dot q concrete.tl)) e) P ↔
      ∃ Q, Decodes (app q e) Q ∧ P = (¬ Q) := by
  constructor
  · intro d
    obtain ⟨_,h,_⟩ := decodes_all_iff.mp d
    have i := h e
    rw [decodes_dot_iff,tl_pair] at i
    exact ⟨_,i,d.unique (decodes_neg i)⟩
  rintro ⟨_,h,rfl⟩
  exact decodes_neg h

theorem Form.neg (h : Form q) : Form (concrete.all (concrete.dot q concrete.tl)) :=
  (h.pull _).all

theorem form_neg_iff : Form (concrete.all (concrete.dot q concrete.tl)) ↔ Form q := by
  refine ⟨fun h e => ?_,Form.neg⟩
  obtain ⟨_,d⟩ := h e
  obtain ⟨_,i,_⟩ := decodes_neg_iff.mp d
  exact ⟨_,i⟩

theorem holds_neg (h : Form q) (e : Completion) :
    Holds (concrete.all (concrete.dot q concrete.tl)) e ↔ ¬ Holds q e := by
  obtain ⟨_,d⟩ := h e
  rw [(decodes_neg d).holds,d.holds]

end Hstar.Observation.Completion.Reflection.Flat
