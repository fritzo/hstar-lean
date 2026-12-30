module

public import Hstar.Oracle.FreshOrbit
public import Hstar.Oracle.FreshTranslation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Zero-set induction by cases and totality

A single test uses the environment itself as the predicate. Substitution
then supplies all instances. Cases turn its ordinary step into the
antecedent of totality, without using data induction inside the proof.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)

def inductionQuery (d : Query) (z s : Completion) (q : Query) :=
  arrow (q.pull (start z)) (arrow (bound d (arrow q (q.pull (advance s)))) (bound d q))

theorem zeros_pull (x p t : Completion) :
    (zeros x p).pull t = zeros (comp x t) (comp p t) := by
  have bot : comp BOT t = BOT := ext_app fun _ => by rw [comp_apply,bot_apply,bot_apply]
  have dist : comp (app (app S p) x) t = app (app S (comp p t)) (comp x t) :=
    concrete.distribute _ _ _
  rw [zeros,Query.eq_pull,dist,bot]
  rfl

theorem test_start (p z : Completion) :
    (test p).pull (start z) = zeros (app K z) p := by
  change (zeros hd (comp p tl)).pull (concrete.push (app K z) I) = _
  rw [zeros_pull,hd_push,assoc,tl_push,comp_id]

theorem test_advance (p s : Completion) :
    (test p).pull (advance s) = zeros (comp s hd) (comp p tl) := by
  rw [test,advance,zeros_pull,hd_push,assoc,tl_push]

theorem test_pack (p : Completion) : (test p).pull pack = test p := by
  rw [test,pack,zeros_pull,hd_push,assoc,tl_push]

theorem test_lift (p f : Completion) :
    (test p).pull (concrete.lift f) = test (comp p f) := by
  change (zeros hd (comp p tl)).pull (concrete.push hd (comp f tl)) = _
  rw [zeros_pull,hd_push,assoc,tl_push,← assoc]
  rfl

theorem advance_lift (s f : Completion) :
    comp (advance s) (concrete.lift f) = comp (concrete.lift f) (advance s) := by
  change comp (advance s) (concrete.push hd (comp f tl)) =
    comp (concrete.push hd (comp f tl)) (advance s)
  simp only [advance,push_comp,assoc,hd_push,tl_push]

theorem start_lift (z f : Completion) :
    comp (start z) f = comp (concrete.lift f) (start z) := by
  change comp (concrete.push (app K z) I) f =
    comp (concrete.push hd (comp f tl)) (concrete.push (app K z) I)
  rw [push_comp,push_comp,assoc,hd_push,tl_push,id_comp,comp_id,
    show comp (app K z) f = app K z from concrete.constant _ _]

theorem induction_pull (d : Query) (z s : Completion) (q : Query) (f : Completion) :
    (inductionQuery d z s q).pull f = inductionQuery d z s (q.pull (concrete.lift f)) := by
  simp only [inductionQuery,arrow_pull,bound_pull,Query.pull_pull,start_lift,advance_lift]

theorem induction_eq (d : Query) (z s k p : Completion) :
    (language z s k d).inductOn p = inductionQuery d z s (test p) := by
  rw [Language.inductOn,mem_eq,mem_eq,mem_eq,inductionQuery,test_start,test_advance]
  rfl

variable {z s k : Completion} {d : Query} {r : Query → Query → Prop}

theorem previous_advance (h : Splits z s k) :
    (test (previous k)).pull (advance s) = test I := by
  rw [test_advance,test]
  unfold zeros
  apply congrArg (fun u => Query.eq u BOT)
  apply ext_app
  intro t
  simp only [subs_apply,comp_apply,previous_at,h.inspect_next,identity_apply]

theorem Logic.zeroInduction (c : Logic r) (h : Splits z s k)
    (cases : Cases r d z s) (tot : Total r d (previous k)) :
    r unit (inductionQuery d z s (test I)) := by
  let a := (test I).pull (start z)
  let b := arrow (test I) ((test I).pull (advance s))
  let p := (unit.meet a).meet (bound d b)
  apply c.introArrow
  apply c.introArrow
  apply c.trans _ tot
  apply cases p (arrow (test (previous k)) (test I))
  · rw [arrow_pull]
    exact c.introArrow (c.trans (c.left _ _) (c.trans (c.left _ _) (c.right _ _)))
  rw [arrow_pull,previous_advance h]
  have t : r p (bound d b) := c.right _ _
  have e := (c.limit _ _ _).mp t
  unfold b at e
  rw [arrow_pull,test_pack,Query.pull_pull,
    show comp (advance s) pack = advance s from by
      rw [advance,pack,push_comp,assoc,hd_push,tl_push]] at e
  exact c.trans (c.pair (c.right _ _) (c.left _ _)) e

theorem Logic.inducts (c : Logic r) (h : Splits z s k) (cases : Cases r d z s)
    (tot : Total r d (previous k)) : Inducts r d z s k := by
  intro p
  have e := c.pull (c.zeroInduction h cases tot) p
  rw [unit_pull,induction_pull,test_lift,id_comp] at e
  rwa [induction_eq]

end Hstar.Observation.Completion.Reflection.Small
