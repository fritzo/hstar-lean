module

public import Hstar.Oracle.WorkLogic
import Hstar.Oracle.WorkBridge

/-! # A signed predicate for unconditional validity without signed sequents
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

theorem modus (z : Term) (d : (proves z).True) (h : (truth (lhs z)).True) :
    (truth (rhs z)).True :=
  ⟨(project z d).2.1,fun e => (project z d).apply (h.2 e)⟩

theorem weaken (p q : Term) (a : (formed p).True) (d : (truth q).True) :
    (seq p q).True :=
  (seq_iff p q).mpr ⟨a,d.1,fun e _ => d.2 e⟩

theorem valid_push (p q : Term) :
    (truth (push p q)).True ↔ (truth p).True ∧ (truth q).True := by
  change Form v(push p q) ∧ (∀ e, Flat.Holds v(push p q) e) ↔ _
  rw [Finite.value_push,form_push_iff]
  simp only [holds_push,forall_and]
  exact ⟨fun i => ⟨⟨i.1.1,i.2.1⟩,i.1.2,i.2.2⟩,
    fun i => ⟨⟨i.1.1,i.2.1⟩,i.1.2,i.2.2⟩⟩

theorem valid_reject (p q : Term) (a : (formed p).True) (d : (formed q).True) :
    (seq p q).True ↔ (truth (Spell.imp p q)).True := by
  have j : Form v(neg q) := by rw [neg_value]; exact Form.neg d
  have i : Form v(push p (neg q)) := by rw [Finite.value_push]; exact Form.push a j
  rw [seq_iff,Spell.imp,valid_neg i,Finite.value_push,neg_value]
  have k : Form v(q) := d
  simp only [holds_push,holds_neg k,not_and,not_not]
  exact ⟨fun s => s.2.2,fun h => ⟨a,d,h⟩⟩

/-- A malformed antecedent cannot be hidden by the implication. -/
theorem implication (p q : Term) : (seq p q).True ↔ (truth (Spell.imp p q)).True := by
  refine ⟨fun i => (valid_reject p q ((seq_iff _ _).mp i).1
    ((seq_iff _ _).mp i).2.1).mp i,fun d => ?_⟩
  have h : Form v(Spell.imp p q) := d.1
  rw [Spell.imp,neg_value,form_neg_iff,Finite.value_push,form_push_iff,
      neg_value,form_neg_iff] at h
  exact (valid_reject _ _ h.1 h.2).mpr d

def detachment : Bundle :=
  [one fun z => ⟨[proves z,truth (lhs z)],truth (rhs z)⟩,
   two fun p q => ⟨[formed p,truth q],seq p q⟩,
   one fun p => ⟨[truth p],formed p⟩,
   two fun p x => ⟨[truth p],truth (p ◆ x)⟩]

theorem detachment_ok : Certified detachment := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil)))
  · exact fun σ d => modus _ d.1 d.2
  · exact fun σ d => weaken _ _ d.1 d.2
  · exact fun σ d => (show (truth (σ 0)).True from d).1
  intro σ d
  have h : (truth (σ 0)).True := d
  change Form v(σ 0 ◆ σ 1) ∧ ∀ e, Flat.Holds v(σ 0 ◆ σ 1) e
  rw [dot_value]
  exact ⟨Form.pull h.1 _,fun e => (holds_dot _ _ _).mpr (h.2 _)⟩

def conjunction : Bundle :=
  [two fun p q => ⟨[truth p,truth q],truth (push p q)⟩,
   two fun p q => ⟨[truth (push p q)],truth p⟩,
   two fun p q => ⟨[truth (push p q)],truth q⟩]

theorem conjunction_ok : Certified conjunction := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil))
  · exact fun σ d => (valid_push _ _).mpr d
  · exact fun σ d => ((valid_push (σ 0) (σ 1)).mp d).1
  exact fun σ d => ((valid_push (σ 0) (σ 1)).mp d).2

def asImplication := both seq (fun p q => truth (Spell.imp p q))
theorem asImplication_ok : Certified asImplication := certify_both implication

def negativeModus : Bundle :=
  [one fun z => ⟨[proves z,falsehood (rhs z)],falsehood (lhs z)⟩,
   two fun p x => ⟨[falsehood (p ◆ x)],falsehood p⟩]

theorem negativeModus_ok : Certified negativeModus := by
  refine certified_cons ?_ (certified_cons ?_ nil)
  · intro σ d
    exact fun i => d.2 (modus (σ 0) d.1 i)
  intro σ d
  have h : ¬ (truth (σ 0 ◆ σ 1)).True := d
  intro a
  apply h
  change Form v(σ 0 ◆ σ 1) ∧ ∀ e, Flat.Holds v(σ 0 ◆ σ 1) e
  rw [dot_value]
  exact ⟨Form.pull a.1 _,fun e => (holds_dot _ _ _).mpr (a.2 _)⟩

end Hstar.Observation.Completion.Reflection.Work
