module

import Hstar.Oracle.FlatRepack
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.WorkLogic
import Hstar.Oracle.WorkBridge

/-! # Which failures are local, and how formation forces non-strictness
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

theorem proof_form (z : Term) (i : (proves z).True) : Form v(z) := by
  obtain ⟨p,q,e,j⟩ := i
  rw [e]
  exact j.1.push j.2.1

theorem nonstrict (p : Term) (i : Form v(p)) : ¬ (strict p).True := by
  obtain ⟨_,d⟩ := i v(BOT)
  intro j
  exact d.ne_bot (Eq.trans j DataTerms.value_bot)

theorem failure {p q : Term} (hp : Form v(p)) (hq : Form v(q)) :
    (bad p q).True ↔ ∃ e, Flat.Holds v(p) e ∧ ¬ Flat.Holds v(q) e := by
  rw [bad_iff,Flat.Seq]
  simp only [hp,hq,true_and,not_forall]
  exact ⟨fun ⟨x,h,j⟩ => ⟨x,h,j⟩,fun ⟨x,h,j⟩ => ⟨x,h,j⟩⟩

theorem missing_form : (bad BOT T).True ∧
    ¬ ∃ e, Flat.Holds v(BOT) e ∧ ¬ Flat.Holds v(T) e := by
  refine ⟨(bad_iff _ _).mpr (fun i => nonstrict _ i.1 (bot_at _)),?_⟩
  rintro ⟨e,_,n⟩
  exact n (true_top.2 e)

theorem some_only : (Claim.nle I BOT).True ∧ (bad T (order I BOT)).True ∧
    ¬ (truth (neg (order I BOT))).True := by
  have n : ¬ v(I) ≤ v(BOT) := by
    intro h
    have j := app_mono h (le_refl (Completion.embed (Top.top : Behavior)))
    rw [bot_at,DataTerms.value_bot,show v(I) = Completion.embed (Algebra.denote Term.identity)
      from rfl,identity_apply] at j
    exact Complement.apart (le_antisymm (embed_bot_le _) j)
  refine ⟨n,not_congr ((proof_iff _).trans (valid_order I BOT)) |>.mpr n,fun i => ?_⟩
  apply (valid_neg (order_form _ _)).mp i v(BOT)
  rw [order_at,bot_at,show v(I) = Completion.embed (Algebra.denote Term.identity) from rfl,
    identity_apply]

def shapes : Bundle :=
  [one fun x => ⟨[proves x],formed x⟩,
   one fun x => ⟨[formed x],.no .strict x⟩,
   one fun x => ⟨[proves x],.no .strict x⟩,
   one fun x => ⟨[strict x],.no .proof x⟩]

theorem shapes_ok : Certified shapes := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil)))
  · exact fun σ i => proof_form _ i
  · exact fun σ i => nonstrict _ i
  · exact fun σ i => nonstrict _ (proof_form _ i)
  exact fun σ i j => nonstrict _ (proof_form _ j) i

theorem valid_left (z : Term) (d : (proves z).True) :
    (truth z).True ↔ (truth (lhs z)).True := by
  have f := project z d
  obtain ⟨p,q,e,j⟩ := d
  have k : v(lhs z) = p := by rw [lhs,dot_value,first_value,e,concrete.hd_push]
  refine ⟨fun i => ⟨f.1,fun x => ?_⟩,fun i => ⟨?_,fun x => ?_⟩⟩
  · rw [k]
    have m := i.2 x
    rw [e,holds_push] at m
    exact m.1
  · rw [e]
    exact j.1.push j.2.1
  have m := i.2 x
  rw [k] at m
  rw [e,holds_push]
  exact ⟨m,j.apply m⟩

def validity : Bundle :=
  [one fun z => ⟨[proves z,truth (lhs z)],truth z⟩,
   one fun z => ⟨[proves z,truth z],truth (lhs z)⟩,
   one fun z => ⟨[proves z,falsehood z],falsehood (lhs z)⟩]

theorem validity_ok : Certified validity := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil))
  · exact fun σ i => (valid_left _ i.1).mpr i.2
  · exact fun σ i => (valid_left _ i.1).mp i.2
  exact fun σ i => (not_congr (valid_left _ i.1)).mp i.2

end Hstar.Observation.Completion.Reflection.Work
