module

public import Hstar.Oracle.CutArithmetic

/-! # Linear syntax growth before sharing or simplification -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Raw

def nodes : Raw → ℕ
  | .lit _ | .var _ => 1
  | .ap a b => nodes a + nodes b + 1
  | .bind a => nodes a + 1

theorem nodes_ren (p : Raw) (r : ℕ → ℕ) : (p.ren r).nodes = p.nodes := by
  induction p generalizing r <;> simp only [ren, nodes, *]

theorem nodes_imp (p q : Raw) : (p.imp q).nodes = p.nodes + q.nodes + 5 := by
  simp only [imp, neg, both, shift, nodes, nodes_ren]
  omega

theorem nodes_eq (p q : Raw) : (p.eq q).nodes = 2 * (p.nodes + q.nodes) + 11 := by
  simp only [eq, le, ann, both, shift, nodes, nodes_ren]
  omega

theorem nodes_all (p : Raw) : p.all.nodes = p.nodes + 2 := by
  simp only [all, neg, shift, nodes, nodes_ren]

theorem nodes_allNat (p : Raw) : p.allNat.nodes = p.nodes + 48 := by
  rw [allNat, nodes_all, nodes_imp, show (var 0).num.nodes = 41 by rfl]
  omega

theorem nodes_collect (p : Raw) : p.collect.nodes = p.nodes + 57 := by
  rw [collect, nodes, nodes_allNat, nodes_imp, nodes_ren]
  simp only [nodes]

end Hstar.Observation.Completion.Cut.Raw

namespace Hstar.Power
open Base Observation Completion Cut Raw

def nodes : {Γ : Ctx} → {k : Kind} → Expr Γ k → ℕ
  | _, _, .var _ | _, _, .zero | _, _, .bot => 1
  | _, _, .succ a | _, _, .all _ a | _, _, .name a => nodes a + 1
  | _, _, .add a b | _, _, .mul a b | _, _, .eq a b | _, _, .imp a b
  | _, _, .mem a b | _, _, .meet a b => nodes a + nodes b + 1

theorem lower_num_nodes {Γ : Ctx} (a : Term Γ num) : (lower a).nodes ≤ 3 * nodes a := by
  match a with
  | .zero | .var _ => exact Nat.le_succ_of_le (Nat.le_succ_of_le (le_refl 1))
  | .succ a =>
    have h := lower_num_nodes a
    simp only [lower, succ, nodes, Raw.nodes]
    omega
  | .add a b | .mul a b =>
    have h := lower_num_nodes a
    have i := lower_num_nodes b
    simp only [lower, add, mul, nodes, Raw.nodes]
    omega

/-- One node per variable, primitive, application or cut. -/
theorem lower_nodes {Γ : Ctx} {k : Kind} (a : Expr Γ k) :
    (lower a).nodes ≤ 57 * nodes a := by
  induction a with
  | eq a b _ _ =>
    have h := lower_num_nodes a
    have i := lower_num_nodes b
    rw [lower, nodes_eq, nodes]
    omega
  | all t p ih =>
    cases t <;> simp only [lower, numeric, quant, nodes, ↓reduceIte, nodes_allNat, nodes_all,
      Bool.false_eq_true] <;> omega
  | _ =>
    simp only [lower, nodes, Raw.nodes, Raw.zero, Raw.absurd, Raw.add, Raw.mul, Raw.succ, both,
      nodes_collect, nodes_imp]
    omega

end Hstar.Power
