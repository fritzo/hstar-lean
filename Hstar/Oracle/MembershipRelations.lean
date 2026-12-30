module

public import Hstar.Oracle.MembershipSyntax

/-! # Finite operations for formula comprehension

Two projections with joint range the whole square let a single
coordinate carry both an environment and a new bound variable.
This proves a schema for every formula, including parameters.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u

abbrev Rel (α : Type u) := α → α → Prop

variable {α : Type u} {r : Rel α} {ok : Rel α → Prop} {n : Nat}

def Graph (f : α → α) : Rel α := fun x y => f x = y

structure Closed (r : Rel α) (ok : Rel α → Prop) : Prop where
  eq : ok Eq
  mem : ok r
  constant : ∀ z, ok (fun _ y => z = y)
  neg : ∀ {p}, ok p → ok (fun x y => ¬p x y)
  meet : ∀ {p q}, ok p → ok q → ok (fun x y => p x y ∧ q x y)
  converse : ∀ {p}, ok p → ok (fun x y => p y x)
  comp : ∀ {p q}, ok p → ok q → ok (fun x y => ∃ z, p x z ∧ q z y)
  split : ∃ l t : α → α, ok (Graph l) ∧ ok (Graph t) ∧ ∀ x y, ∃ z, l z = x ∧ t z = y

theorem transport {p q : Rel α} (hp : ok p) (i : ∀ x y, p x y ↔ q x y) : ok q := by
  rwa [← show p = q from funext fun x => funext fun y => propext (i x y)]

namespace Closed

variable (h : Closed r ok) {p q : Rel α} {f g : α → α}
include h

theorem graph (a : ok (Graph f)) (b : ok (Graph g)) : ok (Graph (f ∘ g)) := by
  refine transport (h.comp b a) ?_
  simp [Graph]

theorem atom (a : ok (Graph f)) (b : ok (Graph g)) (k : ok p) :
    ok (fun x _ => p (f x) (g x)) := by
  have j := h.neg (h.meet h.eq (h.neg h.eq))
  have e := h.comp a (h.comp k (h.converse b))
  refine transport (h.comp (h.meet h.eq e) j) ?_
  simp [Graph]

theorem impl (a : ok p) (b : ok q) : ok (fun x y => p x y → q x y) := by
  refine transport (h.neg (h.meet a (h.neg b))) ?_
  simp

private theorem existsOver {l t : α → α} {v : Fin n → α → α}
    (ht : ok (Graph t)) (s : ∀ x y, ∃ z, l z = x ∧ t z = y)
    {P : (Fin (n + 1) → α) → Prop}
    (k : ok (fun x _ => P (fun i => Fin.cases l (fun j => v j ∘ t) i x))) :
    ok (fun x _ => ∃ a, P (Fin.cases a (fun j => v j x))) := by
  have e (z : α) : (fun i => Fin.cases l (fun j => v j ∘ t) i z) =
      Fin.cases (l z) (fun j => v j (t z)) := by
    funext i
    cases i using Fin.cases <;> rfl
  refine transport (h.comp (h.converse ht) k) ?_
  intro x _
  constructor
  · rintro ⟨z,i,j⟩
    rw [e z] at j
    exact ⟨l z, (show t z = x from i) ▸ j⟩
  rintro ⟨a,j⟩
  obtain ⟨z,rfl,rfl⟩ := s a x
  exact ⟨z,rfl,by rw [e z]; exact j⟩

theorem compile (p : Formula n) (v : Fin n → α → α) (i : ∀ j, ok (Graph (v j))) :
    ok (fun x _ => p.trueAt r (fun j => v j x)) := by
  obtain ⟨l,t,hl,ht,s⟩ := h.split
  have step {m} (w : Fin m → α → α) (j : ∀ k, ok (Graph (w k))) :
      ∀ k, ok (Graph (Fin.cases l (fun a => w a ∘ t) k)) := by
    intro k
    cases k using Fin.cases
    · exact hl
    · rename_i a
      exact h.graph (f := w a) (g := t) (j a) ht
  induction p with
  | eq x y => exact h.atom (i x) (i y) h.eq
  | mem x y => exact h.atom (i x) (i y) h.mem
  | neg _ ih => exact h.neg (ih v i)
  | and _ _ ih jh => exact h.meet (ih v i) (jh v i)
  | imp _ _ ih jh => exact h.impl (ih v i) (jh v i)
  | or _ _ ih jh =>
    refine transport (h.impl (h.neg (ih v i)) (jh v i)) ?_
    intro x _
    simp only [Formula.trueAt]
    exact ⟨fun k => Classical.or_iff_not_imp_left.mpr k, Or.resolve_left⟩
  | iff _ _ ih jh =>
    refine transport (h.meet (h.impl (ih v i) (jh v i)) (h.impl (jh v i) (ih v i))) ?_
    exact fun _ _ => iff_iff_implies_and_implies.symm
  | ex p ih =>
    exact h.existsOver (P := fun w => p.trueAt r w) (v := v) ht s (ih _ (step v i))
  | all p ih =>
    have j := h.existsOver (P := fun w => ¬p.trueAt r w) (v := v) ht s (h.neg (ih _ (step v i)))
    refine transport (h.neg j) ?_
    simp [Formula.trueAt]

theorem represents (p : Formula (n + 2)) (v : Fin n → α) :
    ok (fun x y => p.trueAt r (Fin.cases x (Fin.cases y v))) := by
  obtain ⟨l,t,hl,ht,s⟩ := h.split
  let w : Fin (n + 2) → α → α := Fin.cases l (Fin.cases t (fun j _ => v j))
  have i : ∀ j, ok (Graph (w j)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact hl
    | succ j =>
      cases j using Fin.cases
      · exact ht
      · exact h.constant (v _)
  have e (z : α) : (fun j => w j z) = Fin.cases (l z) (Fin.cases (t z) v) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  refine transport (h.comp (h.converse hl) (h.meet ht (h.compile p w i))) ?_
  intro x y
  constructor
  · rintro ⟨z,a,b,k⟩
    rw [e z,show l z = x from a,show t z = y from b] at k
    exact k
  intro k
  obtain ⟨z,rfl,rfl⟩ := s x y
  exact ⟨z,rfl,rfl,by rw [e z]; exact k⟩

end Closed
end Hstar.Membership.Relations
