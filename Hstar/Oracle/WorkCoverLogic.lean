module

public import Hstar.Oracle.WorkCover
import Hstar.Oracle.CompletedOrder

/-! # Cut away a nonuniform choice, or supply a uniform witness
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

theorem supply (p f : Term) (a : (formed p).True) (k : (truth (p ◆ push f I)).True) :
    (hit p).True := by
  refine (read p).mpr ⟨Form.all a,fun e => ⟨app v(f) e,?_⟩⟩
  have d : (truth (p ◆ push f I)).True := k
  have h := d.2 e
  rw [dot_value,holds_dot,Finite.value_push,push_at,
    show v(I) = Completion.embed (Algebra.denote I) from rfl,identity_apply] at h
  exact h

theorem cut (p q : Term) (a : (hit p).True) (d : (seq p (q ◆ second)).True) :
    (truth q).True := (forget q).mp (forward _ _ a d)

theorem left (p q : Term) (i : (hit (push p q)).True) : (hit p).True ∧ (hit q).True := by
  have h := (read _).mp i
  rw [Finite.value_push] at h
  have e := form_all_iff.mp h.1
  have l (x y : Completion) :
      (∃ P, Decodes (app v(p) (pair x y)) P) ∧ (∃ Q, Decodes (app v(q) (pair x y)) Q) := by
    obtain ⟨_,j⟩ := e x y
    obtain ⟨_,_,a,b,_⟩ := decodes_push_iff.mp j
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  rw [read,read]
  exact ⟨⟨form_all_iff.mpr fun x y => (l x y).1,fun y =>
    (h.2 y).imp fun _ u => ((holds_push ..).mp u).1⟩,
    ⟨form_all_iff.mpr fun x y => (l x y).2,fun y =>
      (h.2 y).imp fun _ u => ((holds_push ..).mp u).2⟩⟩

def logic : Bundle :=
  [two fun p q => ⟨[hit p,seq p q],hit q⟩,
   two fun p q => ⟨[hit p,seq p (q ◆ second)],truth q⟩,
   two fun p f => ⟨[formed p,truth (p ◆ push f I)],hit p⟩,
   two fun p q => ⟨[hit (push p q)],hit p⟩,
   two fun p q => ⟨[hit (push p q)],hit q⟩] ++
  unary (fun q => hit (q ◆ second)) truth

theorem logic_ok : Certified logic := by
  refine Certified.append ?_ (certify_unary forget)
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ i => forward _ _ i.1 i.2
  · exact fun σ i => cut _ _ i.1 i.2
  · exact fun σ i => supply _ _ i.1 i.2
  · exact fun σ i => (left (σ 0) (σ 1) i).1
  exact fun σ i => (left (σ 0) (σ 1) i).2

end Cover

end Hstar.Observation.Completion.Reflection.Work
