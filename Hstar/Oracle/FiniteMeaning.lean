module

public import Hstar.Oracle.FiniteSequent
import Hstar.Oracle.CompletedOrder

/-! # Interpreting the finite program algebra
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

open Sequent
variable {a : Alphabet} (h : a.Valid)
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

noncomputable def run (p : Program a) : Completion :=
  Quotient.liftOn p value (fun _ _ e => Converts.sound h e)

theorem run_code (t : Term) : run h (code a t) = value t := rfl

theorem run_ap (x y : Program a) :
    run h ((B).ap x y) = app (run h x) (run h y) :=
  Quotient.inductionOn₂ x y value_app

theorem run_dot (x y : Program a) :
    run h ((B).dot x y) = comp (run h x) (run h y) :=
  Quotient.inductionOn₂ x y value_comp

theorem run_sub (x y : Program a) :
    run h ((B).sub x y) = concrete.sub (run h x) (run h y) :=
  Quotient.inductionOn₂ x y value_point

theorem run_push (x y : Program a) :
    run h ((B).push x y) = concrete.push (run h x) (run h y) :=
  Quotient.inductionOn₂ x y value_push

theorem run_bin (f x y : Program a) :
    run h ((B).bin f x y) = concrete.bin (run h f) (run h x) (run h y) :=
  Quotient.inductionOn₃ f x y value_bin

theorem run_hd : run h (B).hd = hd := Merge.value_first
theorem run_tl : run h (B).tl = tl := Merge.value_second
theorem run_i : run h (B).i = I := rfl
theorem run_k : run h (B).k = K := rfl

def Sat (p : Q) (e : Completion) := Holds p.rank (app (run h p.body) e)

theorem eq_at (x y : Program a) (e : Completion) :
    Sat h (Cell.eq x y) e ↔ app (run h x) e = app (run h y) e := by
  change Holds 0 (app (run h ((B).push x y)) e) ↔ _
  simp only [run_push,Holds,push_at,hd_pair,tl_pair]

theorem pull_at (p : Q) (x : Program a) (e : Completion) :
    Sat h (p.pull x) e ↔ Sat h p (app (run h x) e) := by
  simp only [Sat,Cell.pull,run_dot,comp_apply]

theorem meet_at (p q : Q) (e : Completion) :
    Sat h (p.meet q) e ↔ Sat h p e ∧ Sat h q e := by
  unfold Sat Cell.meet
  rw [run_bin,Shallow.Basis.bin_at]
  exact Merge.merge_at _ _ _ _

theorem neg_at (p : Q) (e : Completion) : Sat h p.neg e ↔ ¬ Sat h p e := by
  change Holds (Nat.succ p.rank) (app (run h ((B).dot (B).k p.body)) e) ↔ _
  simp only [Sat,run_dot,run_k,comp_apply,holds_step,k_apply,forall_const]

theorem all_at (p : Q) (e : Completion) : Sat h p.all e ↔ ∀ x, Sat h p (pair x e) := by
  change Holds (Nat.succ p.neg.rank) (app (run h ((B).ap (B).unc p.neg.body)) e) ↔ _
  rw [holds_step]
  apply forall_congr'
  intro x
  rw [run_ap,show run h (B).unc = value unc from rfl,unc_at]
  exact (not_congr (neg_at h p (pair x e))).trans not_not

theorem arrow_at (p q : Q) (e : Completion) :
    Sat h (arrow p q) e ↔ (Sat h p e → Sat h q e) := by
  rw [arrow,neg_at,meet_at,neg_at,not_and,not_not]

theorem bound_at (g p : Q) (e : Completion) :
    Sat h (bound g p) e ↔ ∀ x, Sat h g x → Sat h p (pair x e) := by
  simp only [bound,all_at,arrow_at,pull_at,run_hd,hd_pair]

theorem run_ci : run h (B).ci = box := by
  change value (Term.c ▹ Term.identity) = box
  rw [value_app]
  rfl

theorem direct_at (p : Q) (e : Completion) :
    Sat h (someDirect a p) e ↔ ∃ x, Sat h p (pair x e) := by
  rw [someDirect,neg_at,Sat,holds_step,not_forall]
  apply exists_congr
  intro x
  rw [not_not,run_ap,show run h (B).unc = value unc from rfl,unc_at]
  rfl

theorem choice_at (e : Completion) :
    (∃ x, Sat h (choiceTest a) (pair x e)) ↔ Data (value a.z) (value a.s) e := by
  refine Iff.trans ?_ (Small.orbit_domain h.toSplits e)
  rw [Small.domain,Small.exists_at]
  apply exists_congr
  intro x
  rw [choiceTest,eq_at,Query.eq_at,run_dot,run_dot,run_hd,run_tl,run_code,value_choose,run_ci]

theorem guardAt_iff (s : GuardStyle) (e : Completion) :
    Sat h (guardAt a s) e ↔ Data (value a.z) (value a.s) e := by
  cases s with
  | fold =>
    rw [guardAt,eq_at,run_code,value_comp,value_choose,value_compare,comp_apply,run_ci]
    exact orbit_recognize h.toSplits e
  | fixed =>
    rw [guardAt,eq_at,run_code,value_comp,value_choose,value_fixed,comp_apply,run_ci]
    exact fixed_recognize h.toSplits e
  | witness =>
    rw [guardAt,existsArg,neg_at,all_at,not_forall,← choice_at h]
    exact exists_congr fun x => by rw [neg_at,not_not]
  | direct => rw [guardAt,direct_at,choice_at]

theorem guard_at (e : Completion) :
    Sat h (guardCell a) e ↔ Data (value a.z) (value a.s) e :=
  guardAt_iff h a.style e

end Hstar.Observation.Completion.Reflection.Finite
