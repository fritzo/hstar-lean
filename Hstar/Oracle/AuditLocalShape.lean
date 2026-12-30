module

public import Hstar.Oracle.AuditLocal
public import Hstar.Oracle.LayerStrength
import Hstar.Oracle.AuditPrograms

/-! # Computation of the guarded seed for every based polynomial shape

For the identity constructor and decoder, the seed computes by directed
substitution and constant reductions alone. For other presentations only
the round trip on the chosen ground tuple needs to be checked.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Generation.Layer (Shape)
open LocalData (tags)
open Formal (first second)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k

private theorem box_reduce (x y : Term) :
    Reduces (Term.box ▹ x ▹ y) (y ▹ x) :=
  (Hstar.c_apply I x y).trans ((Hstar.identity_apply y).app_left x)

private theorem pass_reduce (x : Term) :
    Reduces ((Term.box ◆ I) ▹ x) (Term.box ▹ x) :=
  (Hstar.comp_apply Term.box I x).trans ((Hstar.identity_apply x).app_right Term.box)

private theorem inl_reduce (x y z : Term) :
    Reduces (Term.inl ▹ x ▹ y ▹ z) (y ▹ x) := by
  change Reduces ((((Term.b ▹ K) ◆ (Term.box ◆ I)) ▹ x) ▹ y ▹ z) _
  have r := (Hstar.comp_apply (Term.b ▹ K) (Term.box ◆ I) x).trans
    ((pass_reduce x).app_right (Term.b ▹ K))
  exact (Reduces.app_left ((Reduces.app_left r y).trans (Hstar.b_apply K (Term.box ▹ x) y)) z).trans
    (.head (.k _ _) (box_reduce x y))

private theorem inr_reduce (x y z : Term) :
    Reduces (Term.inr ▹ x ▹ y ▹ z) (z ▹ x) := by
  change Reduces (((K ◆ (Term.box ◆ I)) ▹ x) ▹ y ▹ z) _
  have r := (Hstar.comp_apply K (Term.box ◆ I) x).trans ((pass_reduce x).app_right K)
  exact (Reduces.app_left ((Reduces.app_left r y).trans (.single (.k _ _))) z).trans (box_reduce x z)

private theorem cases_reduce (u v x : Term) :
    Reduces (DataTerms.cases u v ▹ x) (x ▹ u ▹ v) :=
  (Hstar.comp_apply (Term.box ▹ v) (Term.box ▹ u) x).trans
    (((box_reduce u x).app_right (Term.box ▹ v)).trans (box_reduce v (x ▹ u)))

private theorem first_reduce (x y : Term) :
    Reduces (first ▹ (Term.pair ▹ x ▹ y)) x :=
  (box_reduce K _).trans ((Hstar.pair_apply x y K).trans (.single (.k _ _)))

private theorem second_reduce (x y : Term) :
    Reduces (second ▹ (Term.pair ▹ x ▹ y)) y :=
  (box_reduce (K ▹ I) _).trans ((Hstar.pair_apply x y (K ▹ I)).trans
    ((Reduces.app_left (.single (.k I x)) y).trans (Hstar.identity_apply y)))

theorem extract_reduce (a : Shape) (h : a.based) : Reduces (a.extract ▹ a.ground) K := by
  induction a with
  | atom => exact .single (.k _ _)
  | slot => contradiction
  | either a b l r =>
    rw [Shape.ground,Shape.extract]
    split
    next m => exact (cases_reduce ..).trans ((inl_reduce ..).trans (l m))
    next m =>
      have n : b.based := by simpa [Shape.based,m] using h
      exact (cases_reduce ..).trans ((inr_reduce ..).trans (r n))
  | both a b l r =>
    rw [Shape.based,Bool.and_eq_true] at h
    rw [Shape.ground,Shape.extract]
    split
    · exact (Hstar.comp_apply ..).trans (((first_reduce ..).app_right _).trans (l h.1))
    exact (Hstar.comp_apply ..).trans (((second_reduce ..).app_right _).trans (r h.2))

variable {a : Shape} {f dec : Term}

theorem shape_seed_reduce (h : a.based) :
    let t := a.alphabet I I
    Reduces (t.k ▹ t.z) K := by
  have e := (Hstar.identity_apply (I ▹ a.ground)).trans (Hstar.identity_apply _)
  exact (Hstar.comp_apply a.extract I (I ▹ a.ground)).trans
    ((Reduces.app_right a.extract e).trans (extract_reduce a h))

theorem shape_seed (h : a.based) (roundTrip : Closed (dec ▹ (f ▹ a.ground)) a.ground) :
    let t := a.alphabet f dec
    Closed (t.k ▹ t.z) K := by
  apply (closed_iff ..).mpr
  change (Algebra.denote ((a.extract ◆ dec) ▹ (f ▹ a.ground)) : Open) = _
  rw [act,compose,← act]
  rw [(closed_iff ..).mp roundTrip]
  exact Algebra.reduces_sound (extract_reduce a h)

theorem shape_eliminate (h : a.based) {x y : Term}
    (d : Finite.Converts (tags (a.alphabet I I)) x y) : Closed x y :=
  (tags_iff _).mpr ⟨(closed_iff ..).mpr (Algebra.reduces_sound (shape_seed_reduce h)),
    fun e => False.elim e⟩ d

theorem trees_eliminate (label : Term) {x y : Term}
    (d : Finite.Converts (tags ((Shape.trees label).alphabet I I)) x y) : Closed x y :=
  shape_eliminate rfl d

end Hstar.Observation.Completion.Reflection.Audit
