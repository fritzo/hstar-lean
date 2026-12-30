module

public import Hstar.Oracle.BisimQuotient
public import Hstar.Oracle.MemberScan
import Mathlib.Data.Set.Finite.Lattice
public import Hstar.Oracle.GuardedMatching

/-! # Hereditarily finite sets from the membership scan

The quotient of insertion trees has exactly the finite subsets of itself
as extensions, provided there is a leaf. All quantification in the set
constructions below takes place in Lean.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
open Matching
variable {α : Type} {A : DataPrograms α}

abbrev Universe (A : DataPrograms α) := Object (Child (A := A))

def obj (t : A.Nodes) : Universe A := denote Child t

def members (x : Universe A) : Set (Universe A) := {u | Member u x}

theorem members_injective (A : DataPrograms α) :
    Function.Injective (members (A := A)) :=
  fun _ _ h => extensional (Set.ext_iff.mp h)

theorem members_empty (A : DataPrograms α) (i : α) : members (obj (empty A i)) = ∅ := by
  ext u
  change Member u (denote Child _) ↔ False
  simp [member_at,child_empty]

theorem members_add (x y : A.Nodes) :
    members (obj (add x y)) = insert (obj x) (members (obj y)) := by
  ext u
  rw [Set.mem_insert_iff]
  change Member u (denote Child _) ↔ u = denote Child x ∨ Member u (denote Child y)
  rw [member_at,member_at]
  constructor
  · rintro ⟨z,h,e⟩
    rcases (child_add _ _ _).mp h with rfl|k
    · exact Or.inl e.symm
    exact Or.inr ⟨_,k,e⟩
  rintro (rfl|⟨z,h,e⟩)
  · exact ⟨x,(child_add _ _ _).mpr (Or.inl rfl),rfl⟩
  exact ⟨z,(child_add _ _ _).mpr (Or.inr h),e⟩

theorem add_comm (x y z : A.Nodes) :
    obj (add x (add y z)) = obj (add y (add x z)) := by
  apply members_injective
  simp only [members_add]
  exact Set.insert_comm _ _ _

theorem add_idem (x y : A.Nodes) : obj (add x (add x y)) = obj (add x y) := by
  apply members_injective
  simp [members_add]

theorem members_finite (x : Universe A) : (members x).Finite := by
  refine Quotient.inductionOn x (fun t => ?_)
  change (members (obj t)).Finite
  induction t using Insertion.induction with
  | e i => rw [members_empty]; exact Set.finite_empty
  | a x y _ h => rw [members_add]; exact h.insert _

theorem foundation (P : Universe A → Prop)
    (step : ∀ x, (∀ y ∈ members x, P y) → P x) (x : Universe A) : P x := by
  refine Quotient.inductionOn x (fun t => induction_members (P := fun s => P (obj s)) ?_ t)
  intro s ih
  apply step
  intro y hy
  obtain ⟨u,e,rfl⟩ := (member_at _ _).mp hy
  exact ih u e

theorem extension (i : α) (s : Set (Universe A)) :
    (∃ x, members x = s) ↔ s.Finite := by
  constructor
  · rintro ⟨x,rfl⟩
    exact members_finite _
  intro h
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨_,members_empty A i⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,rfl⟩ := ih
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    exact ⟨_,members_add x y⟩

theorem separation (i : α) (x : Universe A) (P : Universe A → Prop) :
    ∃ y, members y = {z ∈ members x | P z} :=
  (extension i _).mpr ((members_finite x).subset fun _ h => h.1)

theorem replacement (i : α) (x : Universe A) (f : Universe A → Universe A) :
    ∃ y, members y = f '' members x :=
  (extension i _).mpr ((members_finite x).image f)

theorem union (i : α) (x : Universe A) :
    ∃ y, members y = ⋃ z ∈ members x, members z :=
  (extension i _).mpr ((members_finite x).biUnion fun z _ => members_finite z)

theorem power (i : α) (x : Universe A) :
    ∃ y, members y = {z | members z ⊆ members x} := by
  apply (extension i _).mpr
  exact (members_finite x).powerset.preimage (members_injective A).injOn

theorem equality_check (x y : A.Nodes) :
    obj x = obj y ↔
      ∃ p, app (lhs A.trees A.trees (edge A) (edge A)) p ≤
        app (rhs A.trees A.trees (edge A) (edge A)) p ∧
        app p (pair x.val y.val) ≠ embed (⊥ : Behavior) :=
  denote_eq.trans (witness (edges A) (edges A) _ _)

end Hstar.Observation.Completion.Insertion
