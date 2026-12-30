module

public import Hstar.Oracle.PointBasis
import Hstar.Oracle.AuditPrograms

/-! # One generator under application, and one unary operation under composition
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Hstar.Algebra
open Audit (act compose)
open PointBasis (pass pass_at third)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def five := Term.k ▹ (Term.k ▹ PointBasis.first)
def seed := pass third ◆ pass Term.identity ◆ pass five

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "I" => v(Term.identity)
local notation "K" => v(Term.k)
local notation "G" => v(seed)

theorem seed_at (x : D) : G ⬝ x = x ⬝ v(five) ⬝ I ⬝ v(third) := by
  simp only [seed,compose,pass_at]

theorem square : G ⬝ G = K := by
  rw [seed_at,seed_at]
  simp only [five,PointBasis.first,act,Algebra.k_apply]

theorem total {P : D → Prop} (g : P G) (step : ∀ {x y}, P x → P y → P (x ⬝ y))
    (t : Term) : P v(t) := by
  have k : P K := by rw [← square]; exact step g g
  have i : P I := by simpa only [seed_at,Algebra.k_apply] using step g (step k k)
  have u : P v(third) := by
    simpa only [seed_at,Algebra.k_apply,Algebra.identity_apply] using step g (step k (step k i))
  induction t with
  | k => exact k
  | app _ _ l r => exact step l r
  | s => simpa only [third,act,Algebra.pair_apply,Algebra.k_apply] using step u k
  | j => simpa only [third,act,Algebra.pair_apply,Algebra.k_apply,Algebra.identity_apply]
      using step u (step k i)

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
