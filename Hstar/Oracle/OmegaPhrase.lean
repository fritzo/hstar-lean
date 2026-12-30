module

public import Hstar.Oracle.OmegaCertificate
public import Hstar.Oracle.LoopDomain
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FlatForm
public import Hstar.Oracle.FlatTarget
public import Hstar.Oracle.LoopArithmetic
import Hstar.Oracle.WorkSpelling

/-! # Finite formulas with their interpretations

These constructors build ordinary unranked formulas. Each binder adds
one field to the environment. Correctness includes all completed inputs
and requires no coding of logical syntax within the model.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Omega
open Generation (box)
open DataTerms (value value_comp)
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second push pointwise)
open Flat (Form)
open Work (atom_value dot_value first_value second_value neg_value deny_value)
local infixr:60 " ◆ " => Term.comp

structure Program (f : Completion → Completion) where
  term : Term
  atEnv : ∀ e, app (value term) e = f e

structure Phrase (P : Completion → Prop) where
  term : Term
  form : Form (value term)
  atEnv : ∀ e, Flat.Holds (value term) e ↔ P e

noncomputable abbrev hd := app concrete.hd
noncomputable abbrev tl := app concrete.tl

variable {f g : Completion → Completion} {P Q : Completion → Prop}

namespace Program

def id : Program (fun e => e) := ⟨.identity,by exact Completion.identity_apply⟩

def left : Program hd := ⟨first,by rw [first_value]; exact fun _ => rfl⟩

def right : Program tl := ⟨second,by rw [second_value]; exact fun _ => rfl⟩

def const (t : Term) : Program (fun _ => value t) :=
  ⟨.app .k t,by rw [DataTerms.value_app]; exact k_apply _⟩

def bot : Program (fun _ => embed (⊥ : Behavior)) :=
  ⟨(const .bottom).term,fun e => ((const .bottom).atEnv e).trans DataTerms.value_bot⟩

def after (u : Program f) (v : Program g) : Program (fun e => f (g e)) :=
  ⟨u.term ◆ v.term,fun e => by rw [value_comp,comp_apply,v.atEnv,u.atEnv]⟩

def ap (u : Program f) (v : Program g) : Program (fun e => app (f e) (g e)) :=
  ⟨pointwise u.term v.term,fun e => by
    rw [pointwise,DataTerms.value_app,DataTerms.value_app]
    exact (subs_apply _ _ _).trans (congrArg₂ app (u.atEnv _) (v.atEnv _))⟩

def paired (u : Program f) (v : Program g) : Program (fun e => pair (f e) (g e)) :=
  ⟨push u.term v.term,fun e => by rw [Finite.value_push,push_at,u.atEnv,v.atEnv]⟩

end Program

namespace Phrase

def change (u : Phrase P) (h : ∀ e, P e ↔ Q e) : Phrase Q :=
  ⟨u.term,u.form,fun e => (u.atEnv e).trans (h e)⟩

def eq (u : Program f) (v : Program g) : Phrase (fun e => f e = g e) :=
  ⟨Flat.Spell.atom u.term v.term,by rw [atom_value]; exact .atom _ _,fun e => by
    rw [atom_value,Flat.holds_atom,u.atEnv,v.atEnv]⟩

def neg (u : Phrase P) : Phrase (fun e => ¬ P e) :=
  ⟨Flat.Spell.neg u.term,by rw [neg_value]; exact u.form.neg,fun e => by
    rw [neg_value,Flat.holds_neg u.form,u.atEnv]⟩

def conj (u : Phrase P) (v : Phrase Q) : Phrase (fun e => P e ∧ Q e) :=
  ⟨push u.term v.term,by rw [Finite.value_push]; exact u.form.push v.form,fun e => by
    rw [Finite.value_push,Flat.holds_push,u.atEnv,v.atEnv]⟩

def imp (u : Phrase P) (v : Phrase Q) : Phrase (fun e => P e → Q e) :=
  (u.conj v.neg).neg.change fun _ => by rw [not_and,not_not]

def iff (u : Phrase P) (v : Phrase Q) : Phrase (fun e => P e ↔ Q e) :=
  ((u.imp v).conj (v.imp u)).change fun _ => iff_iff_implies_and_implies.symm

variable {A : Completion → Completion → Prop}

def deny (u : Phrase (fun e => A (tl e) (hd e))) : Phrase (fun e => ∀ x, ¬ A e x) :=
  ⟨Flat.Spell.deny u.term,by rw [deny_value]; exact u.form.all,fun e => by
    rw [deny_value,Flat.holds_all u.form.all]
    exact forall_congr' fun x => not_congr (by
      rw [u.atEnv,show tl (pair x e) = e from tl_pair ..,show hd (pair x e) = x from hd_pair ..])⟩

def all (u : Phrase (fun e => A (tl e) (hd e))) : Phrase (fun e => ∀ x, A e x) :=
  (deny (A := fun e x => ¬ A e x) u.neg).change fun _ => forall_congr' fun _ => not_not

def ex (u : Phrase (fun e => A (tl e) (hd e))) : Phrase (fun e => ∃ x, A e x) :=
  (deny (A := A) u).neg.change fun _ => by simp only [not_forall,Classical.not_not]

def num (u : Program f) : Phrase (fun e => number (f e)) := by
  let t := (Loop.stream Loop.Ground.scott).observer
  have h (x : Completion) : app (value t) x = app box x ↔ number x :=
    Loop.observe_iff Loop.Ground.scott_valid x
  have k : Program (fun _ => box) := by
    have e : value Term.box = box := by rw [Term.box,DataTerms.value_app]; rfl
    exact ⟨(Program.const Term.box).term,fun x => ((Program.const Term.box).atEnv x).trans e⟩
  exact (eq ((Program.const t).ap u) (k.ap u)).change (fun _ => h _)

end Phrase

end Hstar.Observation.Completion.Reflection.Omega
