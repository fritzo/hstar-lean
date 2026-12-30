module

public import Hstar.Oracle.FiniteSpine
public import Hstar.Oracle.InsertionTerms
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.FiniteSemantics

/-! # Background equations for finite saturation

The insertion laws hold on all arguments, including arbitrary subtrees.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Experiment
open Generation Generation.Trees DataTerms Insertion Reflection.Finite
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixl:55 " +ₜ " => Term.join
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "J" => embed (Algebra.denote Term.j)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "I" => embed (Algebra.denote Term.identity)

def read (t : Term) := Term.c ▹ scanTerm ▹ t
def box (x : Term) := Term.c ▹ Term.identity ▹ x

inductive Extra : Term → Term → Prop where
  | idem (x) : Extra (x +ₜ x) x
  | commute (x y) : Extra (x +ₜ y) (y +ₜ x)
  | least (x) : Extra (Term.bottom +ₜ x) x
  | greatest (x) : Extra (x +ₜ Term.top) Term.top
  | absorb (x y) : Extra (x +ₜ (x +ₜ y)) (x +ₜ y)
  | bound (x) : Extra (x +ₜ Term.div ◆ x) (Term.div ◆ x)
  | project (x) : Extra (Term.div ◆ Term.div ◆ x) (Term.div ◆ x)
  | first (x y) : Extra (x +ₜ Term.div ◆ (x +ₜ y)) (Term.div ◆ (x +ₜ y))
  | second (x y) : Extra (y +ₜ Term.div ◆ (x +ₜ y)) (Term.div ◆ (x +ₜ y))
  | empty (x) : Extra (read (Term.inl ▹ x)) Term.bottom
  | insert (x y) : Extra (read (nodeTerm x y)) (box x +ₜ read y)
  | scanEmpty (f x) : Extra (scanTerm ▹ f ▹ (Term.inl ▹ x)) Term.bottom
  | scanInsert (f x y) :
      Extra (scanTerm ▹ f ▹ (nodeTerm x y)) (f ▹ x +ₜ scanTerm ▹ f ▹ y)

theorem eval_join (x y : Term) : value (x +ₜ y) = value x ⊔ value y := by
  rw [Term.join,value_app,value_app,show value .j = J from rfl,j_apply]

theorem eval_read (x : Term) (p : Completion) :
    app (value (read x)) p = app (app scan p) (value x) := by
  rw [read,value_app,value_app,value_scan,show value .c = C from rfl,tran_apply]

theorem eval_box (x : Term) (p : Completion) : app (value (box x)) p = app p (value x) := by
  rw [box,value_app,value_app,show value .c = C from rfl,show value .identity = I from rfl,
    tran_apply,identity_apply]

theorem scan_leaf (p : Completion) (x : Term) :
    app (app scan p) (value (Term.inl ▹ x)) = BOT := by
  rw [value_app,show value .inl = leaf from rfl,unfold_scan,cases_leaf,bot_apply]

theorem scan_node (p : Completion) (x y : Term) :
    app (app scan p) (value (nodeTerm x y)) =
      app p (value x) ⊔ app (app scan p) (value y) := by
  have v : value (nodeTerm x y) = app (app fork (value x)) (value y) := by
    simp only [nodeTerm,value_app,value_comp]
    rfl
  conv_lhs => rw [v,unfold_scan]
  rw [cases_fork,tran_apply,comp_apply,comp_apply]
  change app (comp (app J (app p (value x))) (app scan p)) (value y) = _
  rw [comp_apply,j_apply]

theorem twice (x : Completion) : app DIV (app DIV x) = app DIV x := by
  by_cases h : x = BOT
  · rw [h,Complement.div_zero,Complement.div_zero]
  rw [Kernel.nonzero h,Kernel.nonzero (Ne.symm Complement.apart)]

theorem sound {x y : Term} (d : Extra x y) : value x = value y := by
  cases d with
  | idem => rw [eval_join,sup_idem]
  | commute => rw [eval_join,eval_join,sup_comm]
  | least => rw [eval_join,value_bot,sup_eq_right]; exact embed_bot_le _
  | greatest => rw [eval_join,Merge.value_top,sup_eq_right]; exact le_embed_top _
  | absorb => rw [eval_join,eval_join,sup_eq_right]; exact le_sup_left
  | bound =>
    rw [eval_join,value_comp,Merge.value_div,sup_eq_right,Kernel.consequence]
    exact fun _ h => h
  | project =>
    apply ext_app
    intro t
    simp only [value_comp,Merge.value_div,comp_apply,twice]
  | first =>
    rw [eval_join,value_comp,Merge.value_div,eval_join,sup_eq_right,Kernel.discharge]
    exact fun _ h _ => h
  | second =>
    rw [eval_join,value_comp,Merge.value_div,eval_join,sup_eq_right,Kernel.discharge]
    exact fun _ _ h => h
  | empty =>
    apply ext_app
    intro t
    rw [eval_read,scan_leaf,value_bot,bot_apply]
  | insert =>
    apply ext_app
    intro t
    rw [eval_read,scan_node,eval_join,sup_app,eval_box,eval_read]
  | scanEmpty => rw [value_app,value_app,value_scan,scan_leaf,value_bot]
  | scanInsert =>
    rw [value_app,value_app,value_scan,scan_node,eval_join,value_app,value_app,value_app,value_scan]

def alphabet : Alphabet := { spine .identity .k with extra := Extra }

theorem valid : alphabet.Valid := ⟨(spine_valid _ _).toSplits,sound⟩

theorem consistent :
    ¬ Proves alphabet (Sequent.trivialQ (Program alphabet)) (Sequent.absurdQ (Program alphabet)) :=
  Reflection.Finite.consistent valid

end Hstar.Observation.Completion.Reflection.Experiment
