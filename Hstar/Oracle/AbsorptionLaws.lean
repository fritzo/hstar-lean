module

public import Hstar.Oracle.CompositionLaws
import Hstar.Oracle.AuditPrograms

/-! # Absorption from leastness and two applications to the least program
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

def self := C ▹ S ▹ I ▹ I
def curry := self ◆ (CB ▹ self)

theorem curry_id (left : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x) :
    v(curry) ⬝ v(I) = v(.bottom) := by
  simp only [curry,self,dot,act,Short.blue_at,Short.flip_at,left]
  rfl

theorem top_step : v(.top) = v(.j) ⬝ v(.top) :=
  Algebra.reduces_sound (fixedPoint_unfold .j)

/-- The hypotheses apply to the named extremes, before identifying the finite terms. -/
structure Bounds (D : Type*) [CombinatoryAlgebra D] [PartialOrder D] (lo hi : D) : Prop where
  low : ∀ x : D, lo ≤ x
  least : ∀ f x : D, f ⬝ x ≤ x → Algebra.denote curry ⬝ f ≤ x
  unit : ∀ x : D, Algebra.denote Term.j ⬝ x ⬝ lo = x
  extremes : ∀ x : D, x ≤ x ⬝ lo ⬝ lo → x = hi ∨ x ≤ lo
  lo_absorb : lo = Algebra.denote Term.k ⬝ lo
  hi_absorb : hi = Algebra.denote Term.k ⬝ hi

variable [PartialOrder D] {lo hi : D} (b : Bounds D lo hi)
include b

theorem bottom_eq (left : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x) : v(.bottom) = lo := by
  rw [← curry_id left]
  exact le_antisymm (b.least _ _ (Algebra.identity_apply lo).le) (b.low _)

theorem absorbs {x : D} (i : x ≤ x ⬝ lo ⬝ lo) : x = v(K) ⬝ x := by
  rcases b.extremes x i with e|e
  · rw [e]
    exact b.hi_absorb
  rw [le_antisymm e (b.low _)]
  exact b.lo_absorb

theorem absorbs_top : v(.top) = v(K) ⬝ v(.top) := by
  have h : v(.top) ⬝ lo = v(.top) :=
    (congrArg (fun x : D => x ⬝ lo) top_step).trans (b.unit _)
  apply absorbs b
  rw [h,h]

theorem sufficient (e : Exchange D) (h : Rearranges D)
    (left : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x) : Short.Valid D := by
  intro i
  match i with
  | 0 => exact four e h 0
  | 1 => exact four e h 1
  | 2 => exact four e h 2
  | 3 => exact four e h 3
  | 4 => exact absorbs_top b
  | 5 =>
    change v(.bottom) = v(K) ⬝ v(.bottom)
    rw [bottom_eq b left]
    exact b.lo_absorb

end Audit.Calculation

end Hstar.Observation.Completion.Reflection
