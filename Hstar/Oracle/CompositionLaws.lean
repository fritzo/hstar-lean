module

public import Hstar.Oracle.ShortBasis
import Hstar.Oracle.AuditPrograms

/-! # Composition and exchange suffice to normalize the four closed equations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Audit.Calculation
open Hstar.Algebra
open Short (blue flip dot)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Short.dot
local notation "K" => Term.k
local notation "S" => Term.s
local notation "I" => Term.identity
local notation "B" => Short.blue
local notation "C" => Short.flip
local notation "CB" => C ▹ B
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

def rearrange : Fin 4 → Term × Term
  | 0 => ((B ▹ S) ◆ S ◆ (B ▹ S), (CB ▹ S) ◆ S ◆ (B ▹ S) ◆ S)
  | 1 => (S ◆ (B ▹ K), K)
  | 2 => ((CB ▹ K) ◆ B, B ▹ K)
  | 3 => (CB ▹ I, I)

/-- Composition into a function with its last two arguments exchanged. -/
def Exchange (D : Type*) [CombinatoryAlgebra D] :=
  let b : D := Algebra.denote B
  let c : D := Algebra.denote C
  ∀ x y z : D, b ⬝ (c ⬝ x ⬝ y) ⬝ z = c ⬝ (b ⬝ x ⬝ z) ⬝ y

def Rearranges (D : Type*) [CombinatoryAlgebra D] :=
  ∀ i, (Algebra.denote (rearrange i).1 : D) = Algebra.denote (rearrange i).2

theorem normalize (e : Exchange D) (i : Fin 4) :
    v((rearrange i).1) = v((Short.law i.castSucc.castSucc).1) ∧
    v((rearrange i).2) = v((Short.law i.castSucc.castSucc).2) := by
  match i with
  | 0 =>
    change v((rearrange 0).1) = v((Short.law 0).1) ∧ v((rearrange 0).2) = v((Short.law 0).2)
    simp only [Exchange] at e
    constructor
    · simp only [rearrange,Short.law,dot,act,Short.blue_one v(S)]
    · simp only [rearrange,Short.law,dot,act,e]
  | 1 => exact ⟨rfl,rfl⟩
  | 2 => exact ⟨e v(B) v(K) v(B),rfl⟩
  | 3 => exact ⟨rfl,rfl⟩

theorem four (e : Exchange D) (h : Rearranges D) (i : Fin 4) :
    v((Short.law i.castSucc.castSucc).1) = v((Short.law i.castSucc.castSucc).2) :=
  (normalize e i).1.symm.trans ((h i).trans (normalize e i).2)

end Audit.Calculation

end Hstar.Observation.Completion.Reflection
