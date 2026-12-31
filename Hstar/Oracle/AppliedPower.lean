module

import Hstar.Oracle.LevelPower
public import Hstar.Oracle.AppliedScales

/-! # An internal diagonal set for every callable table

Every pair of nested levels works simultaneously. One additional
assertion suffices for all tables, with no global choice of set names.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Scales
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Work
open Indexed (Rule Named single)
open Indexed.Graded (test_iff)
variable {A : Type} {e : Rel A} {c : A → Rel A} {n : Nat}

/-- In the context of a family, bind the outer and inner levels, a
table, a set in the outer level and a potential member of that set. -/
def diagonal : Rule 1 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 2) (.imp (.mem 0 1)
    (.all (.ex (.meet (.mem 0 3) (.all (.iff (.mem 0 1)
      (.meet (.mem 0 3) (.neg (.entry 2 0 0))))))))))))

theorem diagonal_iff (e : Rel A) (c : A → Rel A) (v : Fin 1 → A) :
    diagonal.trueAt e c v ↔ ∀ V, e V (v 0) → ∀ U, e U (v 0) → e U V →
      ∀ p, ∃ a, e a V ∧ ∀ x, e x a ↔ e x U ∧ ¬ c p x x := by
  simp only [diagonal,Rule.true_imp,Rule.true_ex,Rule.true_iff,Rule.trueAt]
  rfl

theorem diagonal_of (k : Basis e (Named c)) (v : Fin 1 → A) (h : (Indexed.Graded.test false).trueAt e c v) :
    diagonal.trueAt e c v := by
  have g := (test_iff e c false v k).mp h
  apply (diagonal_iff ..).mpr
  intro V j U _ i p
  exact (g.cover j).diagonal g.ambient i (g.neg (p := c p) ⟨p,rfl⟩)

def richer (n : Nat) : Rule 0 := .ex (.meet (Indexed.Graded.test false)
  (.meet (.ex (.ofFormula (path n 0))) diagonal))

def powerClaim (n : Nat) := ((conditions basic).meet (compile (richer n))).ex

theorem power (b : Bool) (n : Nat) : Proves (theory b n) (Key.query (powerClaim n)) := by
  have i : core b ⊆ theory b n := List.Subset.trans (fun _ j => List.mem_append_left _ j)
    (Presents.subset b)
  have k : assume (Key.query (premise n)) ∈ theory b n := List.mem_append_right _ (.head _)
  apply (Key.derive_iff i _).mpr
  apply derive i ((Key.derive_iff i _).mp (.fire k (fun _ => .k) (fun _ j => nomatch j)))
  intro A _ o h
  rw [premise,Form.true,Form.holds_ex] at h
  obtain ⟨z,w⟩ := h
  have j : (acceptsAt n).holds o (single z) := w.1
  rw [acceptsAt,Form.holds,conditions_iff,compile_closed,Indexed.Graded.ask,Rule.true_ex] at j
  obtain ⟨⟨g,l⟩,s,t,r⟩ := j
  rw [powerClaim,Form.true,Form.holds_ex]
  refine ⟨z,?_⟩
  change ((conditions basic).meet _).holds o (single z)
  rw [Form.holds,conditions_iff,compile_closed,richer,Rule.true_ex]
  exact ⟨⟨g,l⟩,s,t,r,diagonal_of (base g l) _ t⟩

end Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Scales
