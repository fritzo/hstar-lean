module

public import Hstar.Projection.Induction
public import Hstar.Oracle.ListCase
import Hstar.Oracle.AuditPrograms

/-! # Three universal replays with the same trace rule

Scott constructors pass the unprocessed tail. The fold supplies the recursive
call. Its constructor equations are deductions from the equational basis.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work
open ScottData (cons)
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "B" => Term.b
local notation "C" => Term.c
local notation "K" => Term.k
local notation "R" => Term.inr
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)

def fold (z h : Term) :=
  Term.leastFixedPoint ▹ ((Term.s ▹ (C ▹ I ▹ z)) ◆ K ◆ h)

def listFold (z op : Term) := fold z (pre op ◆ (C ▹ B))
def mapList (f : Term) := listFold K (cons ◆ f)
def lookup (f : Term) := listFold .bottom (Term.pair ◆ f)
def lists := observe cons K

def addition := fold I (post (post R))
def multiply := fold (K ▹ K) (post (Term.s ▹ addition))
def next := K ▹ R
def numbers := observe next K

variable {z h f g d e : Term}

private theorem unroll (z h : Term) (x : Audit.Open) :
    v(fold z h) ⬝ x = x ⬝ v(z) ⬝ (v(h) ⬝ v(fold z h)) := by
  unfold fold
  conv_lhs => rw [Audit.act,Audit.unfold_fixed]
  simp only [Audit.act,Audit.compose,Algebra.s_apply,Algebra.k_apply,Algebra.c_apply,
    Algebra.identity_apply]

private theorem start (z h : Term) : v(fold z h) ⬝ v(K) = v(z) := by
  rw [unroll,Algebra.k_apply]

private theorem cell (z op : Term) (a t : Audit.Open) :
    v(listFold z op) ⬝ (v(cons) ⬝ a ⬝ t) =
      v(op) ⬝ a ⬝ (v(listFold z op) ⬝ t) := by
  rw [listFold,unroll,ScottData.cons,Audit.compose,Audit.act,Algebra.b_apply,
    Algebra.k_apply,Algebra.pair_apply,Audit.compose,pre,Audit.act,Audit.act,
    Algebra.c_apply,Algebra.b_apply,Algebra.c_apply,Algebra.b_apply]

private theorem change (f d : Term) (a t : Audit.Open) :
    v(post f ◆ d) ⬝ a ⬝ t = v(f) ⬝ (v(d) ⬝ a ⬝ t) := by
  rw [Audit.compose,post,Audit.act,Algebra.b_apply]

private theorem after (f d : Term) (a t : Audit.Open) :
    v(pre f ◆ d) ⬝ a ⬝ t = v(d) ⬝ a ⬝ (v(f) ⬝ t) := by
  rw [Audit.compose,pre,Audit.act,Audit.act,Algebra.c_apply,Algebra.b_apply]

theorem fold_fusion (z op f : Term) :
    Eqn (lists ▹ (listFold z op ◆ mapList f)) (lists ▹ listFold z (op ◆ f)) := by
  apply induction_step (e := op ◆ f)
  · apply compute
    rw [Audit.act,Audit.act,Audit.compose,mapList,listFold,listFold,listFold,start,start,start]
  · apply compute
    apply Audit.open_base.ext
    intro a
    apply Audit.open_base.ext
    intro t
    rw [change,after,Audit.compose,mapList,cell,Audit.compose,cell,Audit.compose,Audit.compose]
  apply compute
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro t
  rw [change,after,cell]

theorem fold_op (z : Term) (k : Eqn f g) : Eqn (listFold z f) (listFold z g) :=
  ((Eqn.refl _).comp ((Eqn.refl K).comp
    ((k.arg (C ▹ B)).comp (.refl (C ▹ B))))).arg Term.leastFixedPoint

theorem map_comp (f g : Term) :
    Eqn (lists ▹ (mapList g ◆ mapList f)) (lists ▹ mapList (g ◆ f)) := by
  refine (fold_fusion K (cons ◆ g) f).trans ((fold_op K (compute ?_)).arg lists)
  apply Audit.open_base.ext
  intro a
  simp only [Audit.compose]

theorem get_map (f : Term) :
    Eqn (lists ▹ (lookup I ◆ mapList f)) (lists ▹ lookup f) := by
  refine (fold_fusion .bottom (Term.pair ◆ I) f).trans
    ((fold_op .bottom (compute ?_)).arg lists)
  apply Audit.open_base.ext
  intro a
  simp only [Audit.compose,Algebra.identity_apply]

private theorem advance (h : Term) (t : Audit.Open) :
    v(fold I (post h)) ⬝ (v(R) ⬝ t) = v(h) ⬝ (v(fold I (post h)) ⬝ t) := by
  rw [unroll,Audit.inj,post,Audit.act,Algebra.b_apply]

private theorem iterate_step {u : Term} (i : Eqn (f ▹ K) (g ▹ K))
    (l : Eqn (f ◆ R) (u ◆ f)) (r : Eqn (g ◆ R) (u ◆ g)) :
    Eqn (numbers ▹ f) (numbers ▹ g) := by
  have lift {p : Term} (k : Eqn (p ◆ R) (u ◆ p)) :
      Eqn (post p ◆ next) (pre p ◆ (K ▹ u)) := by
    refine Eqn.trans (compute ?_) ((k.arg K).trans (compute ?_))
    · apply Audit.open_base.ext
      intro a
      apply Audit.open_base.ext
      intro t
      rw [change,next,Audit.act,Algebra.k_apply,Audit.act,Algebra.k_apply,Audit.compose]
    apply Audit.open_base.ext
    intro a
    apply Audit.open_base.ext
    intro t
    rw [after,Audit.act,Audit.act,Algebra.k_apply,Algebra.k_apply,Audit.compose]
  exact induction_step i (lift l) (lift r)

theorem add_zero : Eqn (numbers ▹ (C ▹ addition ▹ K)) (numbers ▹ I) := by
  apply iterate_step (u := R)
  · apply compute
    simp only [addition,Audit.act,Algebra.c_apply,start,Algebra.identity_apply]
  · apply compute
    apply Audit.open_base.ext
    intro t
    simp only [addition,Audit.compose,Audit.act,Algebra.c_apply,advance]
    rw [post,Audit.act,Algebra.b_apply]
  apply compute
  apply Audit.open_base.ext
  intro t
  simp only [Audit.compose,Algebra.identity_apply]

private theorem succ_apply (t x : Audit.Open) :
    v(addition) ⬝ (v(R) ⬝ t) ⬝ x = v(R) ⬝ (v(addition) ⬝ t ⬝ x) := by
  rw [addition,advance,post,Audit.act,Algebra.b_apply]

theorem add_succ : Eqn (numbers ▹ (pre R ◆ addition)) (numbers ▹ (post R ◆ addition)) := by
  apply iterate_step (u := post R)
  · apply compute
    apply Audit.open_base.ext
    intro x
    simp only [addition,Audit.act,Audit.compose,pre,post,Algebra.c_apply,
      Algebra.b_apply,start,Algebra.identity_apply]
  · apply compute
    apply Audit.open_base.ext
    intro t
    apply Audit.open_base.ext
    intro x
    simp only [Audit.compose,pre,post,Audit.act,Algebra.c_apply,Algebra.b_apply,succ_apply]
  apply compute
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro x
  simp only [Audit.compose,post,Audit.act,Algebra.b_apply,succ_apply]

private theorem lift_succ {p : Term}
    (k : Eqn ((numbers ◆ p) ◆ R) ((numbers ◆ post R) ◆ p)) :
    Eqn ((numbers ◆ p) ◆ R) (relabel R ◆ numbers ◆ p) := by
  refine k.trans (((relabel_step next K R).comp (.refl p)).trans (compute ?_))
  apply Audit.open_base.ext
  intro x
  simp only [numbers,Audit.compose]

theorem add_comm :
    Eqn (numbers ▹ (numbers ◆ addition)) (numbers ▹ (numbers ◆ (C ▹ addition))) := by
  apply iterate_step (u := relabel R)
  · refine Eqn.trans (compute ?_) (add_zero.symm.trans (compute ?_))
    · rw [Audit.act,Audit.compose,Audit.act,addition,start]
    simp only [Audit.act,Audit.compose]
  · apply lift_succ
    apply compute
    apply Audit.open_base.ext
    intro t
    simp only [Audit.compose,addition,advance]
  apply lift_succ
  refine Eqn.trans (compute ?_) ((transpose_step add_succ).trans (compute ?_))
  · apply Audit.open_base.ext
    intro t
    simp only [numbers,Audit.compose,Audit.act]
    apply congrArg
    apply Audit.open_base.ext
    intro x
    simp only [pre,Audit.act,Algebra.c_apply,Audit.compose,Algebra.b_apply]
  apply Audit.open_base.ext
  intro t
  simp only [numbers,Audit.compose,Audit.act]
  apply congrArg
  apply Audit.open_base.ext
  intro x
  simp only [post,Audit.act,Algebra.c_apply,Audit.compose,Algebra.b_apply]

end Hstar.Observation.Completion.Projection
