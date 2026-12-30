module

import Hstar.Oracle.WorkAvailable
public import Hstar.Oracle.WorkAlias
public import Hstar.Oracle.WorkLogic

/-! # A single application for the existence of a witness at every environment
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Cover
open Shallow.Basis (hd_pair tl_pair push_at)

open Seeded.Clauses (put)
open Delta (code)
local notation "E" => Expr ℕ

def body : E := put (Raw.deny (.var 0)) Raw.failure
def key := Alias.name1 body
def hit (p : Term) := proves (key ▹ p)
def property (p : Completion) :=
  Form (concrete.all p) ∧ ∀ e, ∃ x, Flat.Holds p (pair x e)

theorem expand (p : Term) : code (key ▹ p) = code (push (deny p) absurd) :=
  Alias.convert false body (fun _ => p)

theorem read (p : Term) : (hit p).True ↔ property v(p) := by
  have e : v(key ▹ p) = v(push (deny p) absurd) :=
    (equations (List.Subset.refl (core false)) (expand p)).sound (core_certified false)
  change meaning v(key ▹ p) ↔ _
  rw [e,← show (seq (deny p) absurd).True = meaning v(push (deny p) absurd) from rfl,
    seq_iff,deny_value,absurd,atom_value,value_app,value_app,DataTerms.value_bot,Merge.value_top]
  constructor
  · intro h
    refine ⟨h.1,fun z => Classical.byContradiction fun k => ?_⟩
    exact not_holds_fail z (h.apply ((holds_all h.1 z).mpr fun x d => k ⟨x,d⟩))
  rintro ⟨d,h⟩
  refine ⟨d,Form.atom _ _,fun z u => ?_⟩
  obtain ⟨x,k⟩ := h z
  exact ((holds_all d z).mp u x k).elim

theorem forget (p : Term) : (hit (p ◆ second)).True ↔ (truth p).True := by
  rw [read,dot_value,second_value]
  constructor
  · rintro ⟨h,d⟩
    refine ⟨fun e => ?_,fun e => ?_⟩
    · obtain ⟨P,i⟩ := form_all_iff.mp h e e
      rw [decodes_dot_iff,tl_pair] at i
      exact ⟨P,i⟩
    obtain ⟨x,i⟩ := d e
    rwa [holds_dot,tl_pair] at i
  intro h
  have d : (truth p).True := h
  refine ⟨(Form.pull d.1 _).all,fun e => ⟨e,?_⟩⟩
  rw [holds_dot,tl_pair]
  exact d.2 e

theorem forward (p q : Term) (a : (hit p).True) (h : (seq p q).True) : (hit q).True := by
  have d := (seq_iff p q).mp h
  refine (read q).mpr ⟨d.2.1.all,fun e => ?_⟩
  obtain ⟨x,i⟩ := ((read p).mp a).2 e
  exact ⟨x,d.apply i⟩

end Cover

end Hstar.Observation.Completion.Reflection.Work
