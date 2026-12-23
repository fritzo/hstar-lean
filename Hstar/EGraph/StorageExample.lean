module

public import Hstar.EGraph.Marginal

/-!
# Full and sparse storage for the same extensional rule

A local application table with three possible children. We charge three
nullary names plus the requested applications, excluding the separate cost
of defining the children.
-/

@[expose] public section
namespace Hstar.EGraph.Horn.Example

open Compression

def children : Finset Term := {.k, .j, expand .k}

def full := children ×ˢ children

def sparse : Table := {(.k, .k), (expand .k, .j)}

def base : Finset Rule := {leftRule, rightRule}

theorem base_sound : ∀ r ∈ base, r.Sound := by
  simp [base, left_sound, right_sound]

def cost (w : Table) (rs : Finset Rule) := nodes 3 w (row children rs)

private theorem distinct : denoteTerm .j ≠ denoteTerm .k :=
  fun h => not_denoteTerm_j_le_k h.le

theorem full_optimal : optimal 3 full = 7 := by
  classical
  unfold optimal full
  rw [nodes_dense]
  simp [children, expand_eq, distinct, Ne.symm distinct]

theorem sparse_optimal : optimal 3 sparse = 5 := by
  classical
  simp [optimal, nodes, sparse, expand_eq, Ne.symm distinct]

theorem full_gain : cost full base = 12 ∧ cost full (base ∪ etaRules) = optimal 3 full := by
  rw [full_optimal]
  decide +kernel

theorem sparse_no_gain : cost sparse base = 5 ∧
    cost sparse (base ∪ etaRules) = optimal 3 sparse := by
  rw [sparse_optimal]
  decide +kernel

end Hstar.EGraph.Horn.Example
