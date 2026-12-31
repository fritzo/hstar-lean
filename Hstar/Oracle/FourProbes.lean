module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.MergeSwitch

/-! # Four relabelings force preservation of application and of every finite program -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

open Reflection
open Formal (first second pointwise)
open Shallow.Basis (concrete hd_pair tl_pair)

def Commutes (F : (ι → Completion) → Completion) (p : Term) :=
  ∀ x, F (fun i => value p •ₐ x i) = value p •ₐ F x

def seed := Term.k ▹ (Term.pair ▹ Term.s ▹ (Term.pair ▹ Term.k ▹ Term.j))

structure Natural (F : (ι → Completion) → Completion) : Prop where
  left : Commutes F first
  right : Commutes F second
  apply : Commutes F (pointwise first second)
  basis : Commutes F seed

def Fixes (F : (ι → Completion) → Completion) (p : Completion) :=
  F (fun _ => p) = p

theorem Commutes.maps {p : Term} {x : Completion} (h : Commutes F p)
    (i : Fixes F x) : Fixes F (value p •ₐ x) :=
  (h (fun _ => x)).trans (congrArg _ i)

namespace Natural
variable (h : Natural F)
include h

theorem ap (x y : ι → Completion) :
    F (fun i => x i •ₐ y i) = F x •ₐ F y := by
  let z := fun i => pair (x i) (y i)
  have a := h.left z
  have b := h.right z
  have c := h.apply z
  simp only [z,Merge.point_at,Merge.value_first,Merge.value_second,hd_pair,tl_pair] at a b c
  rwa [← a,← b] at c

theorem finite (t : Term) : Fixes F (value t) := by
  have p := h.basis (fun _ => I)
  simp only [seed,value_app] at p
  have v : Fixes F (pair (value .s) (pair (value .k) (value .j))) := by
    change F (fun _ => K •ₐ pair (value .s) (pair (value .k) (value .j)) •ₐ I) =
      K •ₐ pair (value .s) (pair (value .k) (value .j)) •ₐ F (fun _ => I) at p
    unfold Fixes
    simpa only [k_apply] using p
  have w := h.right.maps v
  rw [Merge.value_second,tl_pair] at w
  induction t with
  | s => simpa only [Merge.value_first,hd_pair] using h.left.maps v
  | k => simpa only [Merge.value_first,hd_pair] using h.left.maps w
  | j => simpa only [Merge.value_second,tl_pair] using h.right.maps w
  | app f a i j =>
    rw [value_app]
    exact (h.ap (fun _ => value f) (fun _ => value a)).trans (congrArg₂ app i j)

end Natural

end Hstar.Observation.Completion.Relabel
