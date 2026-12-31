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

section
universe v
variable {α : Type u} {β : Type v} (f : α → β) (b : β)

def extend (v : Fin n → α) : Fin (n + 1) → β :=
  Fin.snoc (α := fun _ => β) (f ∘ v) b

theorem extend_cons (v : Fin n → α) (x : α) :
    Fin.cases (f x) (extend f b v) = extend f b (Fin.cases x v) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [extend,extend,Fin.snoc_last,← Fin.succ_last,Fin.cases_succ,Fin.snoc_last]
  | cast j =>
    rw [extend,extend,Fin.snoc_castSucc]
    cases j using Fin.cases <;>
      simp only [Function.comp_apply,Fin.snoc_castSucc,Fin.castSucc_zero,Fin.cases_zero,
        ← Fin.succ_castSucc,Fin.cases_succ]

theorem relative {e : α → α → Prop} {r : β → β → Prop}
    (inj : Function.Injective f) (m : ∀ x y, r (f x) (f y) ↔ e x y)
    (j : ∀ y, r y b ↔ ∃ x, f x = y) (p : Formula n) (v : Fin n → α) :
    (within p).trueAt r (extend f b v) ↔ p.trueAt e v := by
  induction p with
  | eq =>
    simp only [within,Formula.trueAt,extend,Fin.snoc_castSucc,Function.comp_apply,inj.eq_iff]
  | mem =>
    simp only [within,Formula.trueAt,extend,Fin.snoc_castSucc,Function.comp_apply]
    exact m ..
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | or _ _ ih jh => exact or_congr (ih _) (jh _)
  | imp _ _ ih jh => exact imp_congr (ih _) (jh _)
  | iff _ _ ih jh => exact iff_congr (ih _) (jh _)
  | @all n p ih =>
    have k : extend f b v (Fin.last n) = b := Fin.snoc_last ..
    change (∀ x, r x (extend f b v (Fin.last n)) →
      (within p).trueAt r (Fin.cases x (extend f b v))) ↔ _
    rw [k]
    constructor
    · intro h x
      rw [← ih,← extend_cons]
      exact h _ ((j _).mpr ⟨x,rfl⟩)
    intro h y l
    obtain ⟨x,rfl⟩ := (j _).mp l
    rw [extend_cons]
    exact (ih _).mpr (h x)
  | @ex n p ih =>
    have k : extend f b v (Fin.last n) = b := Fin.snoc_last ..
    change (∃ x, r x (extend f b v (Fin.last n)) ∧
      (within p).trueAt r (Fin.cases x (extend f b v))) ↔ _
    rw [k]
    constructor
    · rintro ⟨y,w,l⟩
      obtain ⟨x,rfl⟩ := (j _).mp w
      rw [extend_cons] at l
      exact ⟨_,(ih _).mp l⟩
    rintro ⟨x,h⟩
    exact ⟨_,(j _).mpr ⟨x,rfl⟩,by rw [extend_cons]; exact (ih _).mpr h⟩

end

noncomputable def lifted (v : Fin n → ZFSet.{u}) := extend up level v

theorem within_iff (p : Formula n) (v : Fin n → ZFSet.{u}) :
    (within p).trueAt relation (lifted v) ↔ p.trueAt relation v :=
  relative up level faithful (e := relation) (r := relation) reflects
    (fun _ => ZFSet.mem_range) p v

def above (p : Sentence) : Sentence := .ex (.and universeAt (within p))

theorem step {p : Sentence} (h : holds relation.{u} p) : holds relation.{u+1} (above p) := by
  have k : Fin.cases level.{u} Fin.elim0 = lifted (n := 0) Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    change level = lifted (n := 0) Fin.elim0 (Fin.last 0)
    rw [lifted,extend,Fin.snoc_last]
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
