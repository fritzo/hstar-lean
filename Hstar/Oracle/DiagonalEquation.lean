module

import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.DiagonalTest
public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.DiagonalSelectors

/-! # One equation for a uniform diagonal

The diagonal summand gives the normalization by taking equal inputs.
The other summand bounds the answer at y by the observation at x.
For a given enumeration, joining over y gives an equivalent unary test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

def row (s x y : Completion) := comp (app (app s x) y) (app box y)

theorem row_at (s x y f : Completion) :
    app (row s x y) f = app (app (app s x) y) (app f y) := by
  rw [row,comp_apply,box_at]

variable {D : Completion → Prop} {s x y e : Completion}

private theorem vanishes (h : row s x y ≤ app box x) (n : ¬ y ≤ x) :
    app (app s x) y = BOT := by
  obtain ⟨t,u,v⟩ := (Reflection.separated_iff y x).mpr n
  have b := app_mono h (le_refl t)
  rw [row_at,box_at,u,v] at b
  exact le_antisymm (bot_of_top b) (embed_bot_le _)

/-- A single binary equation. Only its two arguments are restricted
to the carrier. No enumerator or isolation hypothesis is needed. -/
theorem certified_iff_join :
    Certified D s ↔ ∀ x y, D x → D y → row s x y ⊔ row s x x = app box x := by
  constructor
  · intro h x y i j
    apply ext_app
    intro t
    rw [sup_app,row_at,row_at,h.1 x i,identity_apply,box_at]
    by_cases n : x = y
    · subst y
      rw [h.1 _ i,identity_apply,sup_idem]
    rw [h.off i j n,bot_apply,sup_eq_right.mpr (embed_bot_le _)]
  intro h
  have on (x : Completion) (i : D x) : app (app s x) x = I := by
    have d := h x x i i
    rw [sup_idem] at d
    apply ext_app
    intro u
    have a := congrArg (fun p => app p (app K u)) d
    simp only [row_at,box_at,k_apply] at a
    rw [identity_apply]
    exact a
  have off (x y : Completion) (i : D x) (j : D y) (n : ¬ y ≤ x) :
      app (app s x) y = BOT :=
    vanishes (le_sup_left.trans_eq (h x y i j)) n
  refine certified_iff.mpr fun x i => ⟨on _ i,fun y j v => ?_⟩
  by_cases u : y ≤ x
  · have d := app_mono (le_refl (app s y)) u
    rw [on y j,off y x j i (fun k => v (le_antisymm u k))] at d
    exact (Plotkin.idB_ne_bot (embedding.injective (le_antisymm d (embed_bot_le _)))).elim
  exact off x y i j u

theorem select_rows (h : Enumerates D e) (s x : Completion) :
    select e (app s x) = ⨆ y : {y // D y}, row s x y.val := by
  apply ext_app
  intro f
  rw [select_at h,iSup_app_left]
  exact iSup_congr fun _ => (row_at ..).symm

/-- For an exact enumeration, agreement with the input box on all
members already forces a certificate, even on a general carrier. -/
theorem certified_iff_select (h : Enumerates D e) :
    Certified D s ↔ ∀ x, D x → select e (app s x) = app box x := by
  refine ⟨fun d x i => (Reflection.Finite.recognize h (certified_iff.mp d) x).mpr i,?_⟩
  intro d
  apply certified_iff_join.mpr
  intro x y i j
  have a := d x i
  rw [select_rows h] at a
  have u (z : Completion) (k : D z) : row s x z ≤ app box x :=
    (le_iSup (fun t : {t // D t} => row s x t.val) ⟨z,k⟩).trans_eq a
  refine le_antisymm (sup_le (u y j) (u x i)) (le_trans ?_ le_sup_right)
  rw [← a]
  refine iSup_le fun z => ?_
  apply le_of_app_le
  intro f
  rw [row_at,row_at]
  by_cases v : z.val ≤ x
  · exact app_mono (app_mono le_rfl v) (app_mono le_rfl v)
  rw [vanishes (u z.val z.property) v,bot_apply]
  exact embed_bot_le _

end Hstar.Observation.Completion.Diagonal
