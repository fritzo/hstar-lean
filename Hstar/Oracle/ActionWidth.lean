module

public import Hstar.Oracle.ActionLibrary
public import Hstar.Oracle.ArgumentSubstitution

/-! # Linear extra cost per substitution above a common quadratic library -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => Term.c
local notation "B" => Term.b
variable {m n l : ℕ}

theorem hasBase : base ⊆ library m :=
  fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ i))

theorem hasConstant : parts (constant m) ⊆ library m :=
  fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)

theorem hasColumn (i : Fin m) : parts (column i) ⊆ library m :=
  fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)

theorem columns_cost (is : List (Fin m)) (t : Term) :
    overhead (library m) (columns m is t) ≤ overhead (library m) t + 2 * is.length := by
  induction is generalizing t with
  | nil => simp [columns]
  | cons i is ih =>
    change overhead (library m) (columns m is (column i ◆ t)) ≤ _
    have j := comp_cost (hasBase (m := m)) (column i) t
    rw [free (hasColumn i)] at j
    rw [List.length_cons]
    have := ih (column i ◆ t)
    omega

theorem rename_cost (u : Fin n → Fin m) : overhead (library m) (rename u) ≤ 2 * n := by
  have h := columns_cost (List.ofFn u) (constant m)
  rwa [List.length_ofFn,free hasConstant,zero_add] at h

theorem select_cost (u : Fin n → Fin m) :
    overhead (library m) (select u) ≤ 2 * n + 1 := by
  have h : parts (C ▹ B) ⊆ library m :=
    fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ i))
  have j := app_cost (library m) (C ▹ B) (rename u)
  rw [free h,zero_add] at j
  exact j.trans (Nat.add_le_add_right (rename_cost u) 1)

end Hstar.Observation.Completion.Reflection.Work.Action
