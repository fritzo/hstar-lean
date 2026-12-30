module

public import Hstar.Oracle.PointBasis
import Hstar.Oracle.AuditPrograms

/-! # One generator under application, and one unary operation under composition
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Hstar.Algebra
open Audit (compose)
open PointBasis (pass pass_at)
local infixr:60 " ◆ " => Term.comp

def seed := pass .s ◆ pass .j ◆ pass .k ◆ pass .k ◆ pass Term.identity

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "I" => v(Term.identity)
local notation "K" => v(Term.k)
local notation "G" => v(seed)

theorem seed_at (x : D) : G ⬝ x = x ⬝ I ⬝ K ⬝ K ⬝ v(.j) ⬝ v(.s) := by
  simp only [seed,compose,pass_at]

theorem square : G ⬝ G = v(.s) := by
  rw [seed_at,seed_at]
  simp only [Algebra.identity_apply,Algebra.s_apply,Algebra.k_apply]

theorem chain : G ⬝ v(.s) = K ∧ G ⬝ K = v(.j) := by
  constructor <;> rw [seed_at] <;> simp only [Algebra.identity_apply,Algebra.s_apply,Algebra.k_apply]

theorem total {P : D → Prop} (g : P G) (step : ∀ {x y}, P x → P y → P (x ⬝ y))
    (t : Term) : P v(t) := by
  have s : P v(.s) := by rw [← square]; exact step g g
  have k : P K := by rw [← chain.1]; exact step g s
  have j : P v(.j) := by rw [← chain.2]; exact step g k
  induction t with
  | k => exact k
  | app _ _ l r => exact step l r
  | s => exact s
  | j => exact j

theorem generate {P : D → Prop} (start : P I)
    (combine : ∀ {x y}, P x → P y → P (v(Term.b) ⬝ x ⬝ y))
    (read : ∀ {x}, P x → P (x ⬝ G)) (t : Term) : P v(t) := by
  let Q := fun y : D => ∃ x, P x ∧ x ⬝ G = y
  have g : Q G := ⟨_,start,Algebra.identity_apply _⟩
  have app : ∀ {x y}, Q x → Q y → Q (x ⬝ y) := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,i,rfl⟩
    exact ⟨_,combine (read h) i,Algebra.b_apply ..⟩
  obtain ⟨x,h,e⟩ := total g app t
  rw [← e]
  exact read h

end Single

end Hstar.Observation.Completion.Reflection
