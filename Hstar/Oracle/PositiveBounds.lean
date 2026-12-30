module

public import Hstar.Oracle.AlgebraicReplay

/-! # A positive criterion for using named bounds with the finite translation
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

/-- Only positive equational consequences are needed in a deductive quotient. -/
structure Endpoints (D : Type*) [CombinatoryAlgebra D] (lo hi : D) : Prop where
  least : Algebra.denote curry ⬝ Algebra.denote Term.identity = lo
  low : ∀ x : D, Algebra.denote Term.j ⬝ x ⬝ lo = x
  high : ∀ x : D, Algebra.denote Term.j ⬝ x ⬝ hi = hi
  collapse : ∀ x : D, x ⬝ lo = x → x ⬝ hi = hi → x = hi
  lo_absorb : lo = Algebra.denote Term.k ⬝ lo
  hi_absorb : hi = Algebra.denote Term.k ⬝ hi

variable {lo hi : D} (b : Endpoints D lo hi)
include b

theorem top_eq : v(.top) = hi := by
  have i (x : D) : v(.top) ⬝ x = v(.j) ⬝ v(.top) ⬝ x :=
    congrArg (fun t : D => t ⬝ x) top_step
  exact b.collapse _ ((i _).trans (b.low _)) ((i _).trans (b.high _))

theorem bound_eq (l : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x) : v(.bottom) = lo :=
  (curry_id l).symm.trans b.least

theorem positive (e : Exchange D) (a : Rearranges D) (l : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x) :
    Short.Valid D := by
  intro i
  match i with
  | 0 => exact four e a 0
  | 1 => exact four e a 1
  | 2 => exact four e a 2
  | 3 => exact four e a 3
  | 4 =>
    change v(.top) = v(K) ⬝ v(.top)
    rw [top_eq b]
    exact b.hi_absorb
  | 5 =>
    change v(.bottom) = v(K) ⬝ v(.bottom)
    rw [bound_eq b l]
    exact b.lo_absorb

omit b in
/-- An available negative order fact can discharge the conditional on bounds. -/
theorem collapse_of_apart (n : D → D → Prop) (distinct : n hi lo)
    (back : ∀ x y z, n (x ⬝ z) (y ⬝ z) → n x y)
    (extreme : ∀ x, x ⬝ lo ⬝ lo = x → n x lo → x = hi)
    (bottom : lo = v(K) ⬝ lo)
    (x : D) (u : x ⬝ lo = x) (w : x ⬝ hi = hi) : x = hi := by
  have z : lo ⬝ hi = lo :=
    (congrArg (fun t : D => t ⬝ hi) bottom).trans (Algebra.k_apply ..)
  apply extreme x (by rw [u,u])
  exact back x lo hi (by rwa [w,z])

open Mixed.Algebraic Flat.Pairs Loop.Ground
theorem source {Γ : Power.Ctx} {q : Power.Source.Formula Γ}
    (e : Exchange D) (a : Rearranges D) (l : ∀ x : D, v(B) ⬝ v(I) ⬝ x = x)
    (h : D → Prop) (t : closed h (rules.map Mixed.plain)) (i : Power.Source.Proof [] q) :
    h v(Flat.Spell.target scott .j q.encode) :=
  arithmetic h (positive b e a l) t i

end Audit.Calculation

end Hstar.Observation.Completion.Reflection
