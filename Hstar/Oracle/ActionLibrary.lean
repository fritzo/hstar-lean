module

public import Hstar.Oracle.ActionFootprint
public import Mathlib.Data.Finset.Union
public import Hstar.Oracle.FiniteArguments

/-! # An explicit shared library for selecting from a tuple -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "S" => Term.s
variable {m n l : ℕ}

theorem hasB : parts B ⊆ base :=
  fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ i)

theorem hasC : parts C ⊆ base :=
  fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)

theorem hasI : parts I ⊆ base :=
  fun _ i => Finset.mem_union_right _ i

theorem constant_cost (m : ℕ) : overhead base (constant m) ≤ 2 * m := by
  induction m with
  | zero => rw [constant,free hasI]
  | succ m ih =>
    rw [constant]
    have k : overhead base K = 0 := by exact free (Finset.empty_subset _)
    have h := comp_cost (lib := base) (Finset.Subset.refl _) K (constant m)
    omega

theorem project_cost (i : Fin m) : overhead base (project m i) ≤ 2 * m := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [project]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cases_zero]
      have := constant_cost m
      omega
    rw [Fin.cases_succ]
    have k : overhead base K = 0 := by exact free (Finset.empty_subset _)
    have a := app_cost base K (project m j)
    have := ih j
    omega

theorem distribute_cost (m : ℕ) : overhead base (distribute m) ≤ 3 * m := by
  induction m with
  | zero => rw [distribute,free hasI]
  | succ m ih =>
    rw [distribute]
    have k : overhead base S = 0 := by exact free (Finset.empty_subset _)
    have j := free hasB
    have h := app_cost base B (distribute m)
    have u := comp_cost (lib := base) (Finset.Subset.refl _) S (B ▹ distribute m)
    omega

def column (i : Fin m) := C ▹ distribute m ▹ project m i

theorem column_cost (i : Fin m) : overhead base (column i) ≤ 5 * m + 2 := by
  rw [column]
  have u := app_cost base (C ▹ distribute m) (project m i)
  have v := app_cost base C (distribute m)
  have c := free hasC
  have p := project_cost i
  have d := distribute_cost m
  omega

def library (m : ℕ) := ((base ∪ parts (C ▹ B)) ∪ parts (constant m)) ∪
    Finset.univ.biUnion (fun i : Fin m => parts (column i))

end Hstar.Observation.Completion.Reflection.Work.Action
