module

public import Hstar.Diffusion.Quadratic.Threshold
import Hstar.Diffusion.Quadratic.Confinement

/-!
# Free algebras on nullary and binary function symbols
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

/-- Closed terms, with no equations imposed. -/
inductive Expr (A B : Type) where
  | const : A → Expr A B
  | node : B → Expr A B → Expr A B → Expr A B

def free (A B : Type) : Algebra A B (Expr A B) := ⟨.const, .node⟩

namespace Expr

def eval (M : Algebra A B X) : Expr A B → X
  | .const a => M.gen a
  | .node b t u => M.op b (eval M t) (eval M u)

def leaves : Expr A B → ℕ
  | .const _ => 1
  | .node _ t u => t.leaves + u.leaves

theorem builds (M : Algebra A B X) (t : Expr A B) : Builds M (t.eval M) t.leaves := by
  induction t with
  | const a => exact .gen a
  | node b _ _ ih jh => exact .op b ih jh

end Expr

def freeExterior (A B : Type) : Exterior (free A B) where
  outside _ := True
  closed _ _ _ _ := trivial
  disjoint _ _ _ _ _ := by simp [free]
  decode _ _ _ _ _ _ _ := by simp [free]

private theorem inhabited (G : Grammar A B) : Nonempty A := by
  by_contra! he
  have hz : (fun _ : A => (0 : ℝ)) = (fun _ => 1) := funext fun x => isEmptyElim x
  have hh := congrArg G.generators.expect hz
  simp at hh

theorem free_tight_iff (G : Grammar A B) (h : Positive G) :
    Tight G (free A B) ↔ 2 * G.p ≤ 1 := by
  refine ⟨fun ht => le_of_not_gt fun hp => ?_, tight_of_le G _⟩
  obtain ⟨a⟩ := inhabited G
  apply (freeExterior A B).not_tight G h hp (R := 0) (fun _ _ => trivial) _ (.gen a) ht
  rintro ⟨n, hn, hx⟩
  exact (hx.pos _).not_ge hn

theorem free_boundedEntropy_iff (G : Grammar A B) (h : Positive G) :
    BoundedEntropy G (free A B) ↔ 2 * G.p < 1 := by
  obtain ⟨a⟩ := inhabited G
  exact (freeExterior A B).boundedEntropy_iff G h trivial (.gen a)

end Hstar.Diffusion.Quadratic
