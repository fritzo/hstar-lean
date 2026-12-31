module

public import Hstar.Oracle.ProgramOrderTheory
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # Equations for the largest strict program and Scott closure

A single inequality bounds any observation by its value at the least
input joined with the support of its argument.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "Y" => Term.leastFixedPoint
local notation "V" => Term.closure
local notation "D" => Term.div
local notation "I" => Term.identity
local notation "J" => Indexed.combine
variable {A : Type} {o : Ops A} {s : Bundle}

open DataTerms (value value_bot)

def Extensional (o : Ops A) := ∀ f g, (∀ x, o.ap f x = o.ap g x) → f = g

def extensional : Form 0 := .all (.all
  (.imp (.all (.eq (.ap (.var 2) (.var 0)) (.ap (.var 1) (.var 0))))
    (.eq (.var 1) (.var 0))))

theorem extensional_iff : extensional.true o ↔ Extensional o := by
  simp only [extensional,Form.true,Form.holds,Form.holds_imp]
  rfl

structure Observed (o : Ops A) : Prop extends Ordered o where
  ext : Extensional o
  zero : o.post D (o.const BOT) = o.const BOT
  bound : ∀ f x, Below o (o.ap f x) (J o (o.ap f (o.const BOT)) (o.post D x))
  constant : ∀ x y, o.ap (o.post D x) y = o.post D x
  top : o.post D (o.const I) = o.const TOP
  closure : ∀ f x, o.ap (o.post V f) x = o.post Y (product o (o.post .j x) f)

namespace Observed
open Ordered (join)
local infixl:70 " ⋆ₐ " => Exp.ap

def background : List Equation :=
  [⟨0,.post D (.lit BOT),.lit BOT⟩,
   ⟨2,join (Exp.var 0 ⋆ₐ .var 1) (join (Exp.var 0 ⋆ₐ .lit BOT) (.post D (.var 1))),
     join (Exp.var 0 ⋆ₐ .lit BOT) (.post D (.var 1))⟩,
   ⟨2,Exp.post D (.var 0) ⋆ₐ .var 1,.post D (.var 0)⟩,
   ⟨0,.post D (.lit I),.lit TOP⟩,
   ⟨2,Exp.post V (.var 0) ⋆ₐ .var 1,
     .post Y (Exp.post .b (.post .j (.var 1)) ⋆ₐ .var 0)⟩]

def extra := [fact extensional] ++ close background

theorem iff (h : Ordered o) (e : Extensional o) :
    (∀ i ∈ background, i.Valid o) ↔ Observed o := by
  simp only [background,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨a,b,c,d,u⟩
    exact ⟨h,e,a Fin.elim0,fun f x => b ![f,x],fun f x => c ![f,x],d Fin.elim0,fun f x => u ![f,x]⟩
  intro k
  exact ⟨fun _ => k.zero,fun v => k.bound (v 0) (v 1),fun v => k.constant (v 0) (v 1),
    fun _ => k.top,fun v => k.closure (v 0) (v 1)⟩

theorem concrete_bound (f x : Completion) :
    app f x ≤ app f (value BOT) ⊔ app (value D) x := by
  by_cases i : x = value BOT
  · rw [i]
    exact le_sup_left
  rw [value_bot] at i
  change app f x ≤ _ ⊔ app (embed Behavior.div) x
  rw [(Complement.div_top x).mpr i]
  exact (le_embed_top _).trans le_sup_right

theorem concrete_closure (f x : Completion) :
    app (app (value V) f) x = app (value Y) (comp (app (value .j) x) f) := by
  rw [show value .j = embed (Algebra.denote Term.j) from rfl]
  have k := UniqueFix.unfold (comp (app (embed (Algebra.denote Term.j)) x) f)
  rw [comp_apply,j_apply] at k
  apply le_antisymm
  · exact closure_le (le_sup_left.trans k.ge) (le_sup_right.trans k.ge)
  apply Y_le
  rw [comp_apply,j_apply]
  exact sup_le (le_closure f x) (map_closure_le f x)

theorem model : Observed concrete := by
  refine ⟨Ordered.model,fun _ _ => ext_app,?_,?_,?_,?_,concrete_closure⟩
  · change app (embed Behavior.div) (value BOT) = value BOT
    rw [value_bot]; exact Complement.div_zero
  · intro f x
    rw [Ordered.concrete_le,Ordered.concrete_join]
    exact concrete_bound f x
  · intro x y
    change app (app (embed Behavior.div) x) y = app (embed Behavior.div) x
    by_cases e : x = embed (⊥ : Behavior)
    · rw [e,Complement.div_zero,bot_apply]
    rw [(Complement.div_top _).mpr e,top_apply]
  change app (embed Behavior.div) (embed (Algebra.denote Term.identity)) = value TOP
  rw [Merge.value_top]
  apply (Complement.div_top _).mpr
  intro k
  have a := identity_apply (embed (Top.top : Behavior))
  rw [k,bot_apply] at a
  exact Complement.apart a

theorem sound : Certified extra :=
  (certified_cons (fun _ _ => claim_iff.mpr (extensional_iff.mpr model.ext)) Work.nil).append
    (close_ok _ ((iff Ordered.model model.ext).mpr model))

theorem recover (m : Interprets o s) (h : Ordered o) (a : extra ⊆ s) : Observed o := by
  have i : fact extensional ∈ s := a (List.mem_append_left _ (.head _))
  have e := extensional_iff.mp (m.proof (.fire i (fun _ => .k) (fun _ j => nomatch j)))
  exact (iff h e).mp (m.equations fun _ k => a (List.mem_append_right _ k))

end Observed
end Hstar.Observation.Completion.Reflection.FirstOrder
