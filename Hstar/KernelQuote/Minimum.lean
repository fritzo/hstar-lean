module

public import Hstar.KernelQuote.Matrix
import Mathlib.Data.List.Sublists

/-! # Find a shortest separating sublist by exhaustive search -/

@[expose] public section
namespace Hstar.KernelQuote

namespace Table
variable {n m : Nat}

def choose {α : Type} (ok : List α → Bool) (d : List α) : List (List α) → List α
  | [] => d
  | x :: xs =>
    let y := choose ok d xs
    if ok x && decide (x.length < y.length) then x else y

theorem choose_spec {α : Type} (ok : List α → Bool) (d : List α) (h : ok d = true)
    (xs : List (List α)) :
    ok (choose ok d xs) = true ∧
      ∀ x ∈ xs, ok x = true → (choose ok d xs).length ≤ x.length := by
  induction xs with
  | nil => simp [choose,h]
  | cons x xs ih =>
    rw [choose]
    split
    · rename_i e
      obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp e
      refine ⟨k,?_⟩
      intro y hy v
      rcases List.mem_cons.mp hy with rfl | m
      · exact le_rfl
      exact (of_decide_eq_true l).le.trans (ih.2 _ m v)
    · rename_i e
      refine ⟨ih.1,?_⟩
      intro y hy v
      rcases List.mem_cons.mp hy with rfl | m
      · simpa [v] using e
      exact ih.2 _ m v

def project (A : Fin n → Bits m) (l : List (Fin m)) (x : Fin n) : Bits l.length :=
  fun k => A x (l.get k)

def Separates (A : Fin n → Bits m) (l : List (Fin m)) :=
  ∀ x y, project A l x = project A l y → A x = A y

instance (A : Fin n → Bits m) (l : List (Fin m)) : Decidable (Separates A l) := by
  unfold Separates project Bits
  infer_instance

def minimum (A : Fin n → Bits m) : List (Fin m) :=
  choose (fun l => decide (Separates A l)) (List.finRange m) (List.finRange m).sublists

theorem minimum_spec (A : Fin n → Bits m) :
    Separates A (minimum A) ∧
      ∀ l : List (Fin m), l.Sublist (List.finRange m) → Separates A l →
        (minimum A).length ≤ l.length := by
  have e : Separates A (List.finRange m) := by
    intro x y h
    funext k
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_finRange k)
    rw [← hj]
    exact congrFun h j
  have b := choose_spec (fun l => decide (Separates A l)) (List.finRange m)
    (decide_eq_true e) (List.finRange m).sublists
  exact ⟨of_decide_eq_true b.1,fun l hl s => b.2 l (List.mem_sublists.mpr hl) (decide_eq_true s)⟩

def compact (A : Fin n → Bits m) := project A (minimum A)

theorem compact_faithful (A : Fin n → Bits m) :
    Faithful A (compact A) (compact fun y x => A x y) := by
  rw [faithful_iff]
  exact ⟨(minimum_spec A).1,fun y v e x =>
    congrFun ((minimum_spec (fun y x => A x y)).1 y v e) x⟩

end Table

end Hstar.KernelQuote
