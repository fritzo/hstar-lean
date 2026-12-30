module

public import Hstar.Oracle.OrbitStages
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.MergeSwitch

/-! # Structural conversions for a locally decoded alphabet
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow DataTerms Reflection.Finite
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "C" => embed (Algebra.denote Term.c)

def resume (u a x : Term) :=
  (unc ▹ bin a (bin u second first) second) ◆ x

/-- The seed is a closed equation. The other three conversions just
compute constants, the right injection and the unfolding of a fold. -/
inductive Equation (a : Alphabet) : Term → Term → Prop where
  | extra {x y} : a.extra x y → Equation a x y
  | seed : Equation a (a.k ◆ (Term.k ▹ a.z)) (Term.k ▹ Term.k)
  | applyConst (f x) : Equation a (pointwise (Term.k ▹ f) x) (f ◆ x)
  | branch (x u v) : Equation a (pointwise (pointwise (Term.inr ◆ x) u) v) (pointwise v x)
  | unfoldFold (f b x y) : Equation a (bin (a.fold ▹ f ▹ b) x y)
      (pointwise (pointwise (a.k ◆ y) (f ◆ x)) (resume (a.fold ▹ f ▹ b) b x))

/-- Reuse the existing quotient on the two *tags* K and R with the
identity decoder. In particular its global cancellation equation is
for R and never for the user's constructor. -/
def tags (a : Alphabet) : Alphabet where
  z := Term.k
  s := Term.inr
  k := Term.identity
  extra := Equation a

theorem resume_at (u b x : Term) (t : Completion) :
    app (value (resume u b x)) t =
      comp (app (app C (value b)) (app (value x) t)) (app (value u) (app (value x) t)) := by
  apply ext_app
  intro y
  simp only [resume,value_comp,comp_apply,value_app,unc_at,value_bin,Shallow.Basis.bin_at,
    Merge.value_first,Merge.value_second,tl_pair,hd_pair,tran_apply]

variable {a : Alphabet} (h : a.OrbitValid)

include h in
theorem Equation.sound {x y : Term} (e : Equation a x y) : value x = value y := by
  induction e with
  | extra b => exact h.sound b
  | seed =>
    apply ext_app
    intro t
    rw [value_comp,comp_apply,value_app,value_app]
    change app _ (app (app K _) t) = app (app K K) t
    rw [k_apply,h.seed,k_apply]
  | applyConst =>
    apply ext_app
    intro t
    rw [Merge.point_at,value_app,value_comp,comp_apply,show value .k = K from rfl,k_apply]
  | branch =>
    apply ext_app
    intro t
    have right (u v w : Completion) : app (app (app R u) v) w = app w u := by
      approximate_completion
      exact Behavior.inr_apply _ _ _
    simp only [Merge.point_at,value_comp,comp_apply,show value .inr = R from rfl,right]
  | unfoldFold =>
    apply ext_app
    intro t
    simp only [value_bin,Shallow.Basis.bin_at,Merge.point_at,resume_at,
      value_app,value_fold,value_comp,comp_apply]
    exact Splits.fold_at _ _ _ _ _

theorem tags_valid (h : a.OrbitValid) : (tags a).Valid := by
  refine ⟨⟨identity_apply _,?_⟩,fun e => Equation.sound h e⟩
  apply ext_app
  intro x
  exact (comp_apply I R x).trans (identity_apply _)

end Hstar.Observation.Completion.Reflection.LocalData
