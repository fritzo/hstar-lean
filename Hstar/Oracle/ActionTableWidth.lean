module

public import Hstar.Oracle.ActionBudget
public import Mathlib.Data.Fintype.Prod
import Hstar.Oracle.ActionWidth

/-! # An explicit quadratic bound covering both sides of every table entry -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixr:60 " ◆ " => Term.comp
variable {m n l : ℕ}

variable {M : Type*} [Monoid M] (e : Fin n ≃ M)

def entries := Finset.univ.biUnion (fun p : Fin n × Fin n =>
  parts (act e (e p.1) ◆ act e (e p.2)))

theorem entries_cost : (entries e \ allActions e).card ≤ n * n * 2 := by
  have h : base ⊆ allActions e := fun _ i => Finset.mem_union_left _ (hasBase i)
  have f := pack_bound (allActions e) (Finset.univ : Finset (Fin n × Fin n))
    (fun p => act e (e p.1) ◆ act e (e p.2)) 2 (by
      intro p
      have s := comp_cost h (act e (e p.1)) (act e (e p.2))
      rwa [free (contains e _),free (contains e _),zero_add,zero_add] at s)
  rwa [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at f

def terms := entries e ∪ allActions e

theorem complete (a b : M) :
    parts (act e a ◆ act e b) ∪ parts (act e (a * b)) ⊆ terms e := by
  intro t i
  rcases Finset.mem_union.mp i with h|h
  · apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨(e.symm a,e.symm b),Finset.mem_univ _,by
      simp only [Equiv.apply_symm_apply]; exact h⟩
  exact Finset.mem_union_right _ (contains e _ h)

theorem bound :
    (terms e \ base).card ≤ 1 + 2 * n + n * (5 * n + 2) + n * (2 * n + 1) + n * n * 2 := by
  rw [terms,← Finset.sdiff_union_self_eq_union]
  refine (union_width ..).trans ?_
  rw [Nat.add_comm]
  exact Nat.add_le_add (total e)
    ((Finset.card_le_card Finset.sdiff_subset).trans (entries_cost e))

end Hstar.Observation.Completion.Reflection.Work.Action
