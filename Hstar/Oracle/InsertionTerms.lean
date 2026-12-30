module

public import Hstar.Oracle.InsertionSets
public import Hstar.Oracle.LocalReflection
public import Hstar.Oracle.MatchingTerms
import Hstar.Oracle.ReflectedMatching

/-! # Comparing two finite set presentations by one equation

A leaf label and the binary constructor give a syntax for representatives.
Set equality is existence of a completed solution to the compiled equation.
The rank-one result uses a single witness for all comparisons.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
open Matching DataTerms Generation Reflection

local notation "BOT" => embed (⊥ : Behavior)

variable {α : Type} {A : DataPrograms α} {d : DataTerms}

def nodeTerm (x y : Term) : Term :=
  .app (.app (.comp (.app .b .k) .pair) x) y

theorem spell (labels : ∀ i, ∃ t, value t = A.point i) (x : A.Nodes) :
    ∃ t, value t = x.val := by
  induction x using Insertion.induction with
  | e i =>
    obtain ⟨t,h⟩ := labels i
    exact ⟨.app .inl t,by rw [value_app,h]; rfl⟩
  | a x y l r =>
    obtain ⟨u,h⟩ := l
    obtain ⟨v,k⟩ := r
    exact ⟨nodeTerm u v,by simp only [nodeTerm,value_app,value_comp,h,k]; rfl⟩

def memberTerm (d : DataTerms) := Term.app scanTerm d.trees.test

theorem member_value (h : d.Spells A) : value (memberTerm d) = edge A := by
  rw [memberTerm,value_app,value_scan,h.trees.test]
  rfl

def distinguish (d : DataTerms) (u v : Term) :=
  Matching.Syntax.exclude d.trees.enum d.trees.enum (memberTerm d) (memberTerm d) u v

theorem distinguish_at (h : d.Spells A) {x y : A.Nodes} {u v : Term}
    (hx : value u = x.val) (hy : value v = y.val) :
    NoRoot (value (distinguish d u v)) ↔ obj x ≠ obj y := by
  have edgeTest : Edge A.trees Child (value (memberTerm d)) := by
    rw [member_value h]
    exact edges A
  exact (Matching.Syntax.exclude_at h.trees.enum h.trees.enum edgeTest edgeTest
    (i := x) (j := y) hx hy).trans (not_congr denote_eq.symm)

theorem reflected_equality {M : Completion → Prop} (m : ClosedPrograms M) (r : ReflectsAt M 1)
    (h : A.Inside M) :
    ∃ p, M p ∧ ∀ x y : A.Nodes, app p (pair x.val y.val) ≠ BOT ↔ obj x = obj y := by
  have ms : M scan := by rw [← value_scan]; exact m.finite _
  have me : M (edge A) := m.ap ms (h.trees m).test
  obtain ⟨p,mp,hp⟩ := reflected_similar (edges A) (edges A) m
    (h.trees m).enum (h.trees m).enum me me r
  exact ⟨p,mp,fun x y => (hp x y).trans denote_eq.symm⟩

end Hstar.Observation.Completion.Insertion
