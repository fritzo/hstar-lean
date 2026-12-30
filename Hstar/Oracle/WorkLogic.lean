module

public import Hstar.Oracle.WorkZero

/-! # Direct substitution, equality tests, formation and separate classical laws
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

def proves (p : Term) := Claim.yes .proof p
def ok (p : Term) := seq p p
def lhs (p : Term) := first ◆ p
def rhs (p : Term) := second ◆ p

theorem ok_iff (p : Term) : (ok p).True ↔ Form v(p) := (seq_iff p p).trans seq_self

theorem project (p : Term) (h : (proves p).True) : Seq v(lhs p) v(rhs p) := by
  obtain ⟨x,y,e,j⟩ := h
  rw [lhs,rhs,dot_value,dot_value,first_value,second_value,e,concrete.hd_push,concrete.tl_push]
  exact j

theorem pull (z x : Term) (h : (proves z).True) : (proves (z ◆ x)).True := by
  obtain ⟨p,q,e,j⟩ := h
  change meaning v(z ◆ x)
  rw [dot_value,e,concrete.push_dot]
  exact ⟨_,_,rfl,j.pull _⟩

def direct : Bundle :=
  [two fun z x => ⟨[proves z],proves (z ◆ x)⟩,
   two fun x y => ⟨[],ok (atom x y)⟩,
   two fun p x => ⟨[ok p],seq p (atom x x)⟩]

theorem direct_ok : Certified direct := by
  refine certified_cons (fun σ => pull (σ 0) (σ 1)) (certified_cons ?_ (certified_cons ?_ nil))
  · intro σ _
    apply (ok_iff _).mpr
    rw [atom_value]
    exact Form.atom _ _
  intro σ d
  apply (seq_iff _ _).mpr
  rw [atom_value]
  exact Seq.identity ((ok_iff _).mp d).refl _

def keep (x : Term) := push x second
def substLeft := lhs first
def substRight := rhs first
def replace (p : Term) := seq
  (push (atom substLeft substRight) (p ◆ keep substRight)) (p ◆ keep substLeft)

theorem replace_iff (p : Term) (i : Form v(p)) : (replace p).True := by
  rw [replace,seq_iff,Finite.value_push,atom_value,dot_value,dot_value,keep,keep,
    Finite.value_push,Finite.value_push,second_value]
  exact Seq.leibniz i.refl _ _ _

def classicalRules : Bundle :=
  [one fun p => ⟨[ok p],seq (neg (neg p)) p⟩,one fun p => ⟨[ok p],replace p⟩,
   one fun p => ⟨[ok p],ok (deny p)⟩]

theorem classicalRules_ok : Certified classicalRules := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil))
  · intro σ d
    apply (seq_iff _ _).mpr
    rw [neg_value,neg_value]
    exact Seq.dne ((ok_iff _).mp d).refl
  · intro σ d
    exact replace_iff _ ((ok_iff _).mp d)
  intro σ d
  apply (ok_iff _).mpr
  rw [deny_value]
  exact ((ok_iff _).mp d).all

def formation : Bundle :=
  unary formed ok ++
  [two fun x y => ⟨[],formed (atom x y)⟩,
   two fun p q => ⟨[formed p,formed q],formed (push p q)⟩,
   two fun p x => ⟨[formed p],formed (p ◆ x)⟩,
   one fun p => ⟨[formed p],formed (deny p)⟩,
   one fun z => ⟨[proves z],formed (lhs z)⟩,
   one fun z => ⟨[proves z],formed (rhs z)⟩] ++
  unary formed (fun p => formed (neg p))

theorem formation_ok : Certified formation := by
  refine ((certify_unary (p := formed) (q := ok) (fun p => (ok_iff p).symm)).append ?_).append
    (certify_unary ?_)
  rotate_left
  · intro p
    change Form v(p) ↔ Form v(neg p)
    rw [neg_value,form_neg_iff]
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_
    (certified_cons ?_
    (certified_cons ?_ nil)))))
  · intro σ _
    change Form v(atom (σ 0) (σ 1))
    rw [atom_value]
    exact Form.atom _ _
  · intro σ d
    change Form v(push (σ 0) (σ 1))
    rw [Finite.value_push]
    exact Form.push d.1 d.2
  · intro σ d
    change Form v(σ 0 ◆ σ 1)
    rw [dot_value]
    exact Form.pull d _
  · intro σ d
    change Form v(deny (σ 0))
    rw [deny_value]
    exact Form.all d
  · exact fun σ d => (project (σ 0) d).1
  exact fun σ d => (project (σ 0) d).2.1

end Hstar.Observation.Completion.Reflection.Work
