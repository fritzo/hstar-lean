module

public import Hstar.Oracle.WorkTransitive
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.MergeSwitch

/-! # Finite closure operators and an input separating their results
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Saturate
open DataTerms (value value_app value_comp)
local notation "v(" x ")" => value x
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app
open Formal (pointwise push first second)
open Merge (point_at pair_at value_first value_second)
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "top" => Completion.embed (Top.top : Behavior)

def l : Term := pointwise (.comp .b .closure) .identity
def r : Term := pointwise .b .closure

theorem l_apply (f : Completion) : v(l) ▹ f = left f := by
  rw [l,point_at,value_comp,comp_apply,show v(Term.identity) = I from rfl,identity_apply]
  rfl

theorem r_apply (f : Completion) : v(r) ▹ f = right f := by
  rw [r,point_at]
  rfl

theorem operators : V ▹ v(l) = v(l) ∧ V ▹ v(r) = v(r) ∧ v(l) ≤ v(r) ∧ v(r) ≤ V := by
  refine ⟨closure_of_extensive ?_ ?_,closure_of_extensive ?_ ?_,le_of_app_le ?_,le_of_app_le ?_⟩
  · simpa only [l_apply] using lower
  · simp only [l_apply,left_idem,le_refl,implies_true]
  · intro f
    rw [r_apply]
    exact (lower f).trans (middle f)
  · simp only [r_apply,right_idem,le_refl,implies_true]
  · simpa only [l_apply,r_apply] using middle
  simpa only [r_apply] using upper

theorem left_le {f g : Completion} (h : g ◆ g ≤ g) : left f ≤ g ↔ f ≤ g :=
  ⟨fun i => (lower f).trans i,fun i =>
    (comp_mono (app_mono le_rfl i) i).trans_eq (left_iff.mpr h)⟩

theorem right_le {f g : Completion} (h : g ◆ (I ⊔ g) ≤ g) : right f ≤ g ↔ f ≤ g :=
  ⟨fun i => ((lower f).trans (middle f)).trans i,fun i =>
    (comp_mono i (app_mono le_rfl i)).trans_eq (right_iff.mpr h)⟩

def probe := push (pointwise first second) first
def seed : Term := .app (.app .pair .identity) .bottom

theorem probe_at (x : Completion) : v(probe) ▹ x = pair (hd ▹ x ▹ (tl ▹ x)) (hd ▹ x) := by
  rw [probe,pair_at,point_at,value_first,value_second]

theorem seed_eq : v(seed) = pair I bot := by
  rw [seed,value_app,value_app,DataTerms.value_bot]
  rfl

theorem distinguish : ¬ right v(probe) ▹ v(seed) ≤ left v(probe) ▹ v(seed) := by
  rw [seed_eq,left,right,comp_apply,comp_apply]
  let a := pair I bot
  let b := pair bot I
  have e : v(probe) ▹ a = b := by
    rw [probe_at,hd_pair,tl_pair,identity_apply]
  have p : v(probe) ▹ b ≤ b := by
    rw [probe_at,hd_pair,bot_apply]
    exact app_mono le_rfl (embed_bot_le _)
  have h : a ≤ V ▹ v(probe) ▹ a := le_closure _ _
  have k : b ≤ V ▹ v(probe) ▹ a :=
    e.ge.trans ((app_mono le_rfl h).trans (map_closure_le _ _))
  change ¬ v(probe) ▹ (V ▹ v(probe) ▹ a) ≤ V ▹ v(probe) ▹ (v(probe) ▹ a)
  rw [e,closure_fixed p,probe_at]
  intro d
  have u := app_mono (le_refl hd) d
  rw [hd_pair,hd_pair] at u
  have s : I ≤ bot := (identity_apply I).ge.trans
    ((app_mono ((hd_pair ..).ge.trans (app_mono le_rfl h))
      ((tl_pair ..).ge.trans (app_mono le_rfl k))).trans u)
  have t := app_mono s (le_refl top)
  rw [identity_apply,bot_apply] at t
  exact Complement.apart (le_antisymm (embed_bot_le _) t)

end Saturate

end Hstar.Observation.Completion.Reflection.Work
