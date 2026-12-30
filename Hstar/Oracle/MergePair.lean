module

public import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder

/-! # Binary meet for ranks zero and one
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Merge
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open DataTerms
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div

def conjunction (f g : Term) := push
  (push (first ◆ f) (first ◆ g)) (push (second ◆ f) (second ◆ g))

theorem conjunction_at (f g : Term) (w : Completion) :
    Holds 0 (app (value (conjunction f g)) w) ↔
      Holds 0 (app (value f) w) ∧ Holds 0 (app (value g) w) := by
  simp only [conjunction,Holds,pair_at,value_comp,comp_apply,hd_pair,tl_pair,
    value_first,value_second,Cut.OpenModel.pair_eq]

def zero := curry ▹ conjunction first second

theorem zero_at (x y : Completion) :
    Holds 0 (app (app (value zero) x) y) ↔ Holds 0 x ∧ Holds 0 y := by
  rw [zero,curry_at,conjunction_at,value_first,value_second,hd_pair,tl_pair]

/-- The challenge carries a shared argument and two masks. The two programs
to be compared occupy the first pair. -/
def oneBody :=
  let p := first ◆ second ◆ second
  let q := second ◆ second ◆ second
  let t := first ◆ second
  let x := first ◆ first
  let y := second ◆ first
  conjunction (push (pointwise p (Term.div ◆ q)) Term.bottom)
    (conjunction (mask p (pointwise x t)) (mask q (pointwise y t)))

def one := curry ▹ (curry ▹ oneBody)

theorem one_at (x y w : Completion) :
    let p := app hd (app tl w)
    let q := app tl (app tl w)
    let t := app hd w
    Holds 0 (app (app (app (value one) x) y) w) ↔
      app p (app DIV q) = BOT ∧ Holds 0 (app DIV p ⊔ app x t) ∧
        Holds 0 (app DIV q ⊔ app y t) := by
  simp only [one,oneBody,curry_at,conjunction_at]
  simp only [mask_at,pair_at,point_at,value_comp,
    comp_apply,value_first,value_second,value_div,value_bot,bot_apply,hd_pair,tl_pair,Holds]

theorem root (x y : Completion) :
    (∃ w, Holds 0 (app (app (app (value one) x) y) w)) ↔
      ∃ t, Holds 0 (app x t) ∨ Holds 0 (app y t) := by
  simp only [one_at,← either]
  constructor
  · exact fun ⟨w,h⟩ => ⟨app hd w,app hd (app tl w),app tl (app tl w),h⟩
  rintro ⟨t,p,q,h⟩
  exact ⟨pair t (pair p q),by simpa only [hd_pair,tl_pair] using h⟩

theorem one_spec (x y : Completion) :
    Holds 1 (app (app (value one) x) y) ↔ Holds 1 x ∧ Holds 1 y := by
  rw [holds_step,← not_exists,root,holds_step,holds_step]
  simp only [not_exists,not_or,forall_and]

end Hstar.Observation.Completion.Reflection.Merge
