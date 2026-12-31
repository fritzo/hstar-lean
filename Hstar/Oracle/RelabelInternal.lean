module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.TraceTest
public import Hstar.Oracle.FourProbes
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.RelabelDiagonal

/-! # Four ordinary program equations characterize all substitutions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)
local notation "P" => embed (Algebra.denote Term.pair)
open DataTerms (value value_app)

open Reflection
open Formal (first second pointwise)
open Shallow.Basis (hd_pair tl_pair)
open TraceTest (pre blue)

def Square (u p : Completion) := u ○ (B •ₐ p) = (B •ₐ p) ○ u
theorem square_iff {u p : Completion} : Square u p ↔ ∀ f, u •ₐ (p ○ f) = p ○ (u •ₐ f) :=
  ⟨fun h f => by
    have k := congrArg (fun t => t •ₐ f) h
    simp only [comp_apply] at k
    exact k,
   fun h => ext_app fun f => by rw [comp_apply,comp_apply]; exact h f⟩

structure Internal (u : Completion) : Prop where
  left : Square u (value first)
  right : Square u (value second)
  apply : Square u (value (pointwise first second))
  basis : Square u (value seed)

variable {u : Completion}
namespace Internal

theorem constant_probe {p : Term} (a : Square u (value p)) (z : Completion) :
    Commutes (fun x : Unit → Completion => u •ₐ (K •ₐ x ()) •ₐ z) p := by
  intro x
  have w : K •ₐ (value p •ₐ x ()) = value p ○ (K •ₐ x ()) :=
    ext_app fun v => by rw [k_apply,comp_apply,k_apply]
  dsimp only
  rw [w,(square_iff.mp a),comp_apply]

variable (h : Internal u)
include h

theorem constant (f : Completion) : u •ₐ (K •ₐ f) = K •ₐ f := by
  apply ext_app
  intro z
  have k : Natural (fun x : Unit → Completion => u •ₐ (K •ₐ x ()) •ₐ z) :=
    ⟨constant_probe h.left z,constant_probe h.right z,constant_probe h.apply z,
      constant_probe h.basis z⟩
  rw [k_apply]
  exact k.fixes f

theorem multiplication (f g : Completion) :
    u •ₐ (S •ₐ f •ₐ g) = S •ₐ (u •ₐ f) •ₐ (u •ₐ g) := by
  let t := S •ₐ (B •ₐ P •ₐ f) •ₐ g
  have tt (z : Completion) : t •ₐ z = pair (f •ₐ z) (g •ₐ z) := by
    unfold t
    rw [subs_apply,blue]
    rfl
  have l : value first ○ t = f := ext_app fun z => by
    rw [comp_apply,tt,Merge.value_first,hd_pair]
  have r : value second ○ t = g := ext_app fun z => by
    rw [comp_apply,tt,Merge.value_second,tl_pair]
  have a := square_iff.mp h.left t
  have b := square_iff.mp h.right t
  have c := square_iff.mp h.apply t
  rw [l] at a
  rw [r] at b
  have d : value (pointwise first second) ○ t = S •ₐ f •ₐ g := ext_app fun z => by
    rw [comp_apply,Merge.point_at,← comp_apply (value first) t,← comp_apply (value second) t,l,r,subs_apply]
  rw [d] at c
  rw [c,a,b]
  apply ext_app
  intro z
  rw [comp_apply,Merge.point_at,subs_apply,comp_apply,comp_apply]

theorem all (p : Completion) : Square u p := by
  apply square_iff.mpr
  intro f
  have b (g : Completion) : p ○ g = S •ₐ (K •ₐ p) •ₐ g :=
    ext_app fun z => by rw [comp_apply,subs_apply,k_apply]
  rw [b,h.multiplication,h.constant,← b]

theorem identify : u = C •ₐ B •ₐ (u •ₐ I) := by
  apply ext_app
  intro f
  have j := square_iff.mp (h.all f) I
  rw [pre]
  rwa [show f ○ I = f from ext_app fun z => by rw [comp_apply,identity_apply]] at j

end Internal

end Hstar.Observation.Completion.Relabel
