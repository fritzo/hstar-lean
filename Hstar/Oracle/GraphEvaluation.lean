module

public import Hstar.Oracle.GraphTerms
public import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.CompletedOrder

/-! # Semantics of callback formulas on arbitrary programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Flat
open Formal (first second push)
open DataTerms (value value_comp value_app)
open Shallow.Basis (concrete hd_pair tl_pair)
open Work (atom_value first_value second_value neg_value deny_value)
open Generation (box)
local notation "v(" t ")" => value t
variable {n : Nat}

def fst (z : Completion) := app concrete.hd z
def snd (z : Completion) := app concrete.tl z

def accepts (z x : Completion) := app (fst (snd z)) x = app box x
def contains (z x y : Completion) := app box x ≤ comp (app box y) (fst z)

def interpret {n : Nat} (z : Completion) (v : Fin n → Completion) : Formula n → Prop
  | .eq i j => v i = v j
  | .mem i j => contains z (v i) (v j)
  | .neg p => ¬ interpret z v p
  | .and p q => interpret z v p ∧ interpret z v q
  | .or p q => interpret z v p ∨ interpret z v q
  | .imp p q => interpret z v p → interpret z v q
  | .iff p q => interpret z v p ↔ interpret z v q
  | .all p => ∀ x, accepts z x → interpret z (Fin.cases x v) p
  | .ex p => ∃ x, accepts z x ∧ interpret z (Fin.cases x v) p

def satisfies (z : Completion) (t : List Sentence) :=
  accepts z (snd (snd z)) ∧ ∀ p ∈ t, interpret z Fin.elim0 p

def Expresses (t : Term) (P : Completion → Prop) :=
  Form v(t) ∧ ∀ e, Flat.Holds v(t) e ↔ P e

namespace Expresses
variable {u t : Term} {P Q : Completion → Prop}

theorem atom (x y : Term) :
    Expresses (Spell.atom x y) (fun e => app v(x) e = app v(y) e) := by
  rw [Expresses,atom_value]
  exact ⟨.atom _ _,holds_atom _ _⟩

theorem neg (i : Expresses t P) : Expresses (Spell.neg t) (fun e => ¬ P e) := by
  rw [Expresses,neg_value]
  exact ⟨i.1.neg,fun e => (holds_neg i.1 e).trans (not_congr (i.2 _))⟩

theorem meet (i : Expresses t P) (j : Expresses u Q) :
    Expresses (push t u) (fun e => P e ∧ Q e) := by
  rw [Expresses,Finite.value_push]
  exact ⟨i.1.push j.1,fun e => (holds_push _ _ e).trans (and_congr (i.2 _) (j.2 _))⟩

theorem change (i : Expresses t P) (h : ∀ e, P e ↔ Q e) : Expresses t Q :=
  ⟨i.1,fun e => (i.2 e).trans (h e)⟩

theorem imp (i : Expresses t P) (j : Expresses u Q) :
    Expresses (Spell.imp t u) (fun e => P e → Q e) :=
  (i.meet j.neg).neg.change fun _ => by rw [not_and,not_not]

theorem all (i : Expresses t P) :
    Expresses (every t) (fun e => ∀ x, P (pair x e)) := by
  rw [Expresses,every,deny_value]
  exact ⟨i.neg.1.all,fun e => (holds_all i.neg.1.all e).trans
    (forall_congr' fun _ => (not_congr (i.neg.2 _)).trans not_not)⟩

theorem valid (i : Expresses t P) : (Work.seq Spell.top t).True ↔ ∀ e, P e := by
  rw [Work.proof_iff]
  change (Form v(t) ∧ ∀ e, Flat.Holds v(t) e) ↔ _
  exact ⟨fun h e => (i.2 e).mp (h.2 e),fun h => ⟨i.1,fun e => (i.2 e).mpr (h e)⟩⟩

end Expresses

theorem apply_at (f x : Term) (e : Completion) :
    app v(applyAt f x) e = app (app v(f) e) (app v(x) e) := by
  rw [applyAt,value_app,value_app]
  exact subs_apply ..

theorem eval_at (x : Term) (e : Completion) :
    app v(evalAt x) e = app box (app v(x) e) := by
  rw [evalAt,value_comp,comp_apply,value_app]
  rfl

theorem row_at (z y : Term) (e : Completion) :
    app v(row z y) e = comp (app box (app v(y) e)) (fst (app v(z) e)) := by
  rw [row,apply_at,value_comp,value_comp,comp_apply,comp_apply,eval_at,first_value]
  rfl

theorem domain_at (z x : Term) :
    Expresses (domain z x) (fun e => accepts (app v(z) e) (app v(x) e)) := by
  apply (Expresses.atom _ _).change
  intro e
  rw [apply_at,eval_at,value_comp,value_comp,comp_apply,comp_apply,first_value,second_value]
  rfl

theorem member_at (z x y : Term) :
    Expresses (member z x y) (fun e => contains (app v(z) e) (app v(x) e) (app v(y) e)) := by
  apply (Expresses.atom _ _).change
  intro e
  rw [apply_at,value_comp,comp_apply,eval_at,row_at]
  exact (iff_of_eq (congrArg (fun t => t = _) (j_apply ..))).trans sup_eq_right

theorem tail_at (z : Term) (x e : Completion) :
    app v(z.comp second) (pair x e) = app v(z) e := by
  rw [value_comp,comp_apply,second_value,tl_pair]

theorem next_at (v : Fin n → Term) (x e : Completion) :
    (fun i => app v(next v i) (pair x e)) = Fin.cases x (fun i => app v(v i) e) := by
  funext i
  cases i using Fin.cases with
  | zero => change app v(first) _ = x; rw [first_value,hd_pair]
  | succ i => exact tail_at _ _ _

theorem write_at (z : Term) (v : Fin n → Term) (p : Formula n) :
    Expresses (write z v p) (fun e => interpret (app v(z) e) (fun i => app v(v i) e) p) := by
  induction p generalizing z with
  | eq => exact Expresses.atom _ _
  | mem => exact member_at ..
  | neg _ ih => exact (ih z v).neg
  | and _ _ ih jh => exact (ih z v).meet (jh z v)
  | or _ _ ih jh =>
    apply ((ih z v).neg.meet (jh z v).neg).neg.change
    intro e
    rw [interpret,not_and_or,not_not,not_not]
  | imp _ _ ih jh => exact (ih z v).imp (jh z v)
  | iff _ _ ih jh =>
    exact (((ih z v).imp (jh z v)).meet ((jh z v).imp (ih z v))).change
      fun _ => iff_iff_implies_and_implies.symm
  | all p ih =>
    apply ((domain_at (z.comp second) first).imp (ih (z.comp second) (next v))).all.change
    intro e
    rw [interpret]
    exact forall_congr' fun x => by rw [tail_at,next_at,first_value,hd_pair]
  | ex p ih =>
    apply ((domain_at (z.comp second) first).imp (ih (z.comp second) (next v)).neg).all.neg.change
    intro e
    rw [interpret,not_forall]
    exact exists_congr fun x => by rw [tail_at,next_at,first_value,hd_pair,Classical.not_imp,not_not]

theorem state_at (z : Term) (p : Sentence) :
    Expresses (state z p) (fun e => interpret (app v(z) e) Fin.elim0 p) := by
  apply (write_at z Fin.elim0 p).change
  intro e
  rw [show (fun i : Fin 0 => app v(Fin.elim0 i) e) = Fin.elim0 by funext i; exact i.elim0]

theorem model_at (z : Term) (t : List Sentence) :
    Expresses (model z t) (fun e => satisfies (app v(z) e) t) := by
  induction t with
  | nil =>
    apply (domain_at z (seed z)).change
    intro e
    simp only [seed,value_comp,comp_apply,second_value,satisfies,List.not_mem_nil,
      false_implies,implies_true,and_true]
    rfl
  | cons p t ih =>
    apply ((state_at z p).meet ih).change
    intro e
    simp only [satisfies,List.forall_mem_cons]
    exact and_left_comm

theorem exists_at (t : List Sentence) :
    Expresses (existsModel t) (fun _ => ∃ z, satisfies z t) := by
  apply (model_at first t).neg.all.neg.change
  intro e
  simp only [not_forall,not_not,first_value,hd_pair]

end Hstar.Observation.Completion.Reflection.Direct
