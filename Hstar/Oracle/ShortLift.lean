module

public import Hstar.Oracle.ShortBasis
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.AuditLocalBasis

/-! # Recovering compiled combinators in a short basis by lifting three arguments
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Audit.Short
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
universe u
variable {D : Type u} [CombinatoryAlgebra D] (h : Valid D)
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "K" => v(Term.k)
local notation "I" => v(Term.identity)

@[instance_reducible] def lift (h : Valid D) : CombinatoryAlgebra D where
  app f g := v(.s) ⬝ f ⬝ g
  s := K ⬝ v(.s)
  k := K ⬝ K
  j := K ⬝ v(.j)
  app_s := h.subst
  app_k := h.const

theorem lift_denote (t : Term) :
    @Algebra.denote D (lift h) t = K ⬝ v(t) := by
  induction t with
  | s | k | j => rfl
  | app f x i j =>
    change v(.s) ⬝ @Algebra.denote D (lift h) f ⬝ @Algebra.denote D (lift h) x = _
    rw [i,j,h.map]
    rfl

theorem lift_valid : @Valid D (lift h) := by
  intro i
  rw [lift_denote,lift_denote,h i]

theorem lift_at (x y : D) : @Algebra.app D (lift h) (K ⬝ x) (K ⬝ y) = K ⬝ (x ⬝ y) :=
  h.map _ _

theorem lift_id (x : D) : @Algebra.app D (lift h) (K ⬝ x) I = x := h.eta _

include h
variable {f g : Term}

theorem ext_one (e : ∀ (E : Type u) [CombinatoryAlgebra E], Valid E →
    ∀ x : E, Algebra.denote f ⬝ x = Algebra.denote g ⬝ x) : v(f) = v(g) := by
  have t := @e D (lift h) (lift_valid h) I
  rwa [lift_denote,lift_denote,lift_id,lift_id] at t

theorem ext_two (e : ∀ (E : Type u) [CombinatoryAlgebra E], Valid E →
    ∀ x y : E, Algebra.denote f ⬝ x ⬝ y = Algebra.denote g ⬝ x ⬝ y) :
    ∀ x : D, v(f) ⬝ x = v(g) ⬝ x := by
  intro x
  have t := @e D (lift h) (lift_valid h) (K ⬝ x) I
  rwa [lift_denote,lift_denote,lift_at,lift_at,lift_id,lift_id] at t

theorem ext_three (e : ∀ (E : Type u) [CombinatoryAlgebra E], Valid E →
    ∀ x y z : E, Algebra.denote f ⬝ x ⬝ y ⬝ z = Algebra.denote g ⬝ x ⬝ y ⬝ z) :
    ∀ x y : D, v(f) ⬝ x ⬝ y = v(g) ⬝ x ⬝ y := by
  intro x y
  have t := @e D (lift h) (lift_valid h) (K ⬝ x) (K ⬝ y) I
  rwa [lift_denote,lift_denote,lift_at,lift_at,lift_at,lift_at,lift_id,lift_id] at t

theorem ext (e : ∀ (E : Type u) [CombinatoryAlgebra E], Valid E →
    ∀ x y z : E, Algebra.denote f ⬝ x ⬝ y ⬝ z = Algebra.denote g ⬝ x ⬝ y ⬝ z) :
    v(f) = v(g) := by
  apply ext_one h
  intro E _ u
  apply ext_two u
  intro A _ w
  exact ext_three w e

theorem Valid.blue : v(Short.blue) = v(.b) :=
  ext h fun _ _ _ _ _ _ => (blue_at ..).trans (Algebra.b_apply ..).symm

theorem Valid.flip : v(Short.flip) = v(.c) :=
  ext h fun _ _ _ _ _ _ => (flip_at ..).trans (Algebra.c_apply ..).symm

theorem Valid.long : Basis.Valid D := by
  intro i
  have a := h i
  have j := h.blue
  have k := h.flip
  have b (x : D) : v(.b) ⬝ x = v(.s) ⬝ (K ⬝ x) := j ▸ blue_one x
  match i with
  | 0 => simpa only [Basis.law,law,dot,Term.comp,act,j,k] using a
  | 1 => simpa only [Basis.law,law,dot,Term.comp,act,j,b K] using a
  | 2 =>
    have z : v(.b) = v(.b) ⬝ v(.s) ⬝ K := by
      rw [b v(.s),← j]
      rfl
    simp only [law,dot,act,j,k] at a
    simp only [Basis.law,Term.comp,act]
    conv_rhs => rw [← a]
    rw [← z]
  | 3 =>
    have z : v(.b) ⬝ v(.s) ⬝ K = v(.b) := by
      rw [b v(.s),← j]
      rfl
    simpa only [Basis.law,law,dot,Term.comp,act,j,k,z] using a
  | 4 => exact a
  | 5 => exact a

end Audit.Short

end Hstar.Observation.Completion.Reflection
