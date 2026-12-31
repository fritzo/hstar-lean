module

public import Hstar.Oracle.UniverseSentence

/-! # One level of Lean supplies one more level in the source language -/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Classes (every someIn)
universe u
variable {n : Nat}

def within : {n : Nat} → Formula n → Formula (n + 1)
  | _, .eq i j => .eq i.castSucc j.castSucc
  | _, .mem i j => .mem i.castSucc j.castSucc
  | _, .neg p => .neg (within p)
  | _, .and p q => .and (within p) (within q)
  | _, .or p q => .or (within p) (within q)
  | _, .imp p q => .imp (within p) (within q)
  | _, .iff p q => .iff (within p) (within q)
  | n, .all p => every (Fin.last n) (within p)
  | n, .ex p => someIn (Fin.last n) (within p)

noncomputable def lifted (v : Fin n → ZFSet.{u}) : Fin (n + 1) → ZFSet.{u+1} :=
  Fin.snoc (α := fun _ => ZFSet.{u+1}) (up ∘ v) level

theorem append (v : Fin n → ZFSet.{u}) (x : ZFSet.{u}) :
    Fin.cases (up x) (lifted v) = lifted (Fin.cases x v) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [lifted,lifted,Fin.snoc_last,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last]
  | cast j =>
    rw [lifted,lifted,Fin.snoc_castSucc]
    cases j using Fin.cases <;>
      simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.castSucc_zero,Fin.cases_zero,
        ← Fin.succ_castSucc,Fin.cases_succ]

theorem within_iff (p : Formula n) (v : Fin n → ZFSet.{u}) :
    (within p).trueAt relation (lifted v) ↔ p.trueAt relation v := by
  induction p with
  | eq =>
    simp only [within,Formula.trueAt,lifted,Fin.snoc_castSucc,Function.comp_apply,faithful.eq_iff]
  | mem =>
    simp only [within,Formula.trueAt,lifted,Fin.snoc_castSucc,Function.comp_apply]
    exact reflects ..
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | or _ _ ih jh => exact or_congr (ih _) (jh _)
  | imp _ _ ih jh => exact imp_congr (ih _) (jh _)
  | iff _ _ ih jh => exact iff_congr (ih _) (jh _)
  | @all n p ih =>
    have k : lifted v (Fin.last n) = level := Fin.snoc_last ..
    change (∀ x, x ∈ lifted v (Fin.last n) →
      (within p).trueAt relation (Fin.cases x (lifted v))) ↔ _
    rw [k]
    constructor
    · intro h x
      rw [← ih,← append]
      exact h _ (inside x)
    intro h y l
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp l
    rw [append]
    exact (ih _).mpr (h x)
  | @ex n p ih =>
    have k : lifted v (Fin.last n) = level := Fin.snoc_last ..
    change (∃ x, x ∈ lifted v (Fin.last n) ∧
      (within p).trueAt relation (Fin.cases x (lifted v))) ↔ _
    rw [k]
    constructor
    · rintro ⟨y,j,l⟩
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp j
      rw [append] at l
      exact ⟨_,(ih _).mp l⟩
    rintro ⟨x,h⟩
    exact ⟨_,inside x,by rw [append]; exact (ih _).mpr h⟩

def above (p : Sentence) : Sentence := .ex (.and universeAt (within p))

theorem step {p : Sentence} (h : holds relation.{u} p) : holds relation.{u+1} (above p) := by
  have k : Fin.cases level.{u} Fin.elim0 = lifted (n := 0) Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    change level = lifted (n := 0) Fin.elim0 (Fin.last 0)
    rw [lifted,Fin.snoc_last]
  refine ⟨level,(universe_iff ..).mpr ⟨level_closed,level_infinite⟩,?_⟩
  rw [k,within_iff]
  exact h

def tower : Nat → Sentence
  | 0 => .all (.eq 0 0)
  | 1 => one
  | n + 2 => above (tower (n + 1))

theorem two_model : holds relation.{2} (tower 2) := step.{1} one_model.{0}
theorem three_model : holds relation.{3} (tower 3) := step.{2} two_model

end Hstar.Membership.Hierarchy
