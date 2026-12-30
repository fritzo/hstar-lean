module

public import Hstar.Oracle.LayerPolynomial
public import Hstar.Oracle.LayerEnumeration
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder

/-! # Finite enumerator transformers for polynomial data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "L" => embed (Algebra.denote Term.inl)

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def alternatives (a b : Term) :=
  let l := shift (shift .inl) ◆ a
  let r := shift (shift .inr) ◆ b
  Term.s ▹ (Term.j ◆ l) ▹ r

def pairs (a b : Term) :=
  Term.s ▹ (Term.b ◆ a) ▹ (shift curry ◆ Term.b ◆ b)

def singleton (z : Term) := Term.k ▹ (Term.c ▹ Term.identity ▹ z)

variable {F G : Family} {a b : Term}

theorem value_alternatives (a b : Term) (e : Completion) :
    app (value (alternatives a b)) e =
      comp (app (value a) e) (Orbit.shift L) ⊔ comp (app (value b) e) (Orbit.shift R) := by
  simp only [alternatives,shift,value_app,value_comp]
  change app (app (app S _) _) _ = _
  rw [subs_apply,comp_apply,show value .j = embed (Algebra.denote Term.j) from rfl,j_apply]
  simp only [comp_apply,show value .c = C from rfl,tran_apply]
  rfl

theorem value_pairs (a b : Term) (e : Completion) :
    app (value (pairs a b)) e = DataPrograms.pairEnum (app (value a) e) (app (value b) e) := by
  simp only [pairs,shift,value_app,value_comp,Reflection.Merge.value_curry]
  change app (app (app S _) _) _ = _
  simp only [subs_apply,comp_apply,show value .c = C from rfl,tran_apply]
  rfl

theorem identity_presents : Presents id (value .identity) := by
  intro D
  rw [show value .identity = I from rfl,identity_apply]
  exact boxes_enumerates _

theorem singleton_presents (z : Term) : Presents (fun _ => {value z}) (value (singleton z)) := by
  intro D p
  simp only [singleton,value_app,show value .k = K from rfl,k_apply]
  change app (app box (value z)) p = _
  rw [box_at]
  refine le_antisymm (le_iSup_of_le ⟨value z,rfl⟩ le_rfl) (iSup_le ?_)
  intro x
  exact (congrArg (app p) (show x.val = value z from x.property)).le

theorem Presents.sum (u : Presents F (value a)) (v : Presents G (value b)) :
    Presents (Layer.sum F G) (value (alternatives a b)) := by
  intro D p
  rw [value_alternatives,sup_app,map_enum (u D) L,map_enum (v D) R]
  refine le_antisymm (sup_le (iSup_le fun i => le_iSup_of_le ⟨_,Or.inl i.property⟩ le_rfl)
    (iSup_le fun i => le_iSup_of_le ⟨_,Or.inr i.property⟩ le_rfl)) (iSup_le ?_)
  intro i
  rcases i.property with h|h
  · exact le_sup_of_le_left (le_iSup_of_le ⟨_,h⟩ le_rfl)
  exact le_sup_of_le_right (le_iSup_of_le ⟨_,h⟩ le_rfl)

theorem Presents.product (u : Presents F (value a)) (v : Presents G (value b)) :
    Presents (Layer.product F G) (value (pairs a b)) := by
  intro D p
  rw [value_pairs,DataPrograms.pairEnum_at,u D]
  simp only [comp_apply,v D _,Horn.curry_at]
  refine le_antisymm (iSup_le fun x => iSup_le fun y =>
    le_iSup_of_le ⟨_,x.val,x.property,y.val,y.property,rfl⟩ le_rfl) (iSup_le ?_)
  intro i
  obtain ⟨x,hx,y,hy,e⟩ := i.property
  rw [e]
  exact le_iSup_of_le ⟨x,hx⟩ (le_iSup_of_le ⟨y,hy⟩ le_rfl)

end Hstar.Observation.Completion.Generation.Layer
