module

public import Hstar.Oracle.LayerShape
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Finite action of a polynomial shape on recursive results
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "L" => embed (Algebra.denote Term.inl)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Shape

/-- Map the same program over all recursive positions of one layer. -/
def action : Shape → Term
  | .atom _ => Term.k ▹ Term.identity
  | .slot => Term.identity
  | .either a b =>
    Term.s ▹ (DataTerms.dispatch ◆ (Term.b ▹ Term.inl) ◆ a.action) ▹
      ((Term.b ▹ Term.inr) ◆ b.action)
  | .both a b =>
    Term.s ▹ (Term.s ◆ (Term.b ▹ Term.pair) ◆ shift Reflection.Formal.first ◆
      a.action) ▹
      (shift Reflection.Formal.second ◆ b.action)

def map (a : Shape) (p : Completion) := app (value a.action) p

variable (a b : Shape) (p x y : Completion)

theorem map_atom (z : Term) : (atom z).map p = I := by
  rw [map,action,value_app]
  exact k_apply _ _

theorem map_slot : slot.map p = p := identity_apply p

theorem map_either : (either a b).map p =
    Trees.casesOf (comp L (a.map p)) (comp R (b.map p)) := by
  simp only [map,action,value_app,value_comp,show value .s = S from rfl,subs_apply,comp_apply,
    show value DataTerms.dispatch = DataPrograms.dispatch from rfl,DataPrograms.dispatch_at]
  rfl

theorem map_left : app ((either a b).map p) (app L x) = app L (app (a.map p) x) := by
  rw [map_either,show L = Trees.leaf from rfl,Trees.cases_leaf,comp_apply]

theorem map_right : app ((either a b).map p) (app R y) = app R (app (b.map p) y) := by
  rw [map_either,DataPrograms.cases_right,comp_apply]

theorem map_both : app ((both a b).map p) (pair x y) =
    pair (app (a.map p) x) (app (b.map p) y) := by
  have c (u v : Completion) : app (app (value .b) u) v = comp u v := rfl
  have sh (t : Term) : value (shift t) = Orbit.shift (value t) := by
    rw [shift,value_app,value_app]
    rfl
  simp only [map,action,value_app,value_comp,sh,Reflection.Merge.value_first,
    Reflection.Merge.value_second,show value .s = S from rfl,subs_apply,c,comp_apply,
    Orbit.shift_at,hd_pair,tl_pair]
  rfl

variable {a p x} {q : Completion} {D : Set Completion}

theorem map_mono (h : ∀ y ∈ D, app p y ≤ app q y) (hx : x ∈ a.layer D) :
    app (a.map p) x ≤ app (a.map q) x := by
  induction a generalizing x with
  | atom => rw [map_atom,map_atom]
  | slot => rw [map_slot,map_slot]; exact h _ hx
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app L u) ≤ app _ (app L u)
      rw [map_left,map_left]
      exact app_mono le_rfl (l m)
    rw [map_right,map_right]
    exact app_mono le_rfl (r n)
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both,map_both]
    exact app_mono (app_mono le_rfl (l m)) (r n)

theorem map_id (hx : x ∈ a.layer D) : app (a.map I) x = x := by
  induction a generalizing x with
  | atom => rw [map_atom,identity_apply]
  | slot => rw [map_slot,identity_apply]
  | either a b l r =>
    rcases hx with ⟨u,m,rfl⟩|⟨v,n,rfl⟩
    · change app _ (app L u) = _
      rw [map_left,l m]
      rfl
    rw [map_right,r n]
  | both a b l r =>
    obtain ⟨u,m,v,n,rfl⟩ := hx
    rw [map_both,l m,r n]

end Shape

end Hstar.Observation.Completion.Generation.Layer
