module

public import Hstar.Oracle.WorkOuter
import Hstar.Oracle.WorkValid
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.WorkLogic

/-! # Recover pairing from strictness of one output and turn valid pairs into sequents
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
namespace Outer
open Shallow.Basis (hd_pair tl_pair push_at)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "kc" => Completion.embed (Algebra.denote K)
local notation "yc" => Completion.embed (Algebra.denote Y)
local notation "C" => Term.c

variable {p : Term}

theorem visible (h : (formed p).True) (x : Term) :
    Paired v(p) ↔ (strict (p ▹ x)).True := by
  change _ ↔ app v(p ▹ x) v(BOT) = v(BOT)
  rw [value_app,DataTerms.value_bot]
  exact paired_iff h _

theorem unique (h : (formed p).True) (x : Term) :
    (Claim.yes .unique (p ▹ x)).True ↔ ¬ Paired v(p) := by
  change UniqueFix v(p ▹ x) ↔ _
  rw [value_app]
  constructor
  · intro a d
    obtain ⟨u,w,e⟩ := d v(x)
    rw [e] at a
    apply Complement.apart
    apply le_antisymm (embed_bot_le _)
    apply a <;> rw [Horn.pair_at]
    · rw [top_apply,top_apply]
    rw [bot_apply,bot_apply]
  intro n
  obtain ⟨a,d⟩ := ((uniform h).resolve_left n) v(x)
  rw [d]
  intro u w i j
  rw [k_apply] at i j
  exact i.trans j

theorem recover (h : Paired v(p)) : v(push (lhs p) (rhs p)) = v(p) := by
  apply ext_app
  intro e
  obtain ⟨x,y,d⟩ := h e
  rw [Finite.value_push,push_at,lhs,rhs,value_comp,value_comp,comp_apply,comp_apply,
    first_value,second_value,d,hd_pair,tl_pair]

theorem paired_proof (h : (proves p).True) : Paired v(p) := by
  obtain ⟨x,y,d,_⟩ := h
  intro e
  exact ⟨_,_,by rw [d,push_at]⟩

theorem introduce (h : (truth p).True) (j : Paired v(p)) : (proves p).True := by
  have d : (truth (push (lhs p) (rhs p))).True := by
    change Tag.read .valid v(push (lhs p) (rhs p))
    rwa [recover j]
  have a := (valid_push _ _).mp d
  have r : (seq (lhs p) (rhs p)).True := weaken _ _ a.1.1 a.2
  change meaning v(push (lhs p) (rhs p)) at r
  rw [recover j] at r
  exact r

theorem closure (h : (formed p).True) : (Claim.no .closure p).True := by
  obtain ⟨_,i⟩ := (show Form v(p) from h) top
  intro k
  exact proper i (le_antisymm (le_embed_top _) (extensive k _))

theorem once (h : (formed p).True) :
    v(Y ◆ p) = v(C ▹ p ▹ BOT) := by
  apply ext_app
  intro e
  rw [value_comp,comp_apply,value_app,value_app,DataTerms.value_bot,
    show v(C) = Completion.embed (Algebra.denote C) from rfl,tran_apply]
  exact solved h e

theorem stripped (h : (formed p).True) (n : ¬ Paired v(p)) :
    v(K ◆ Y ◆ p) = v(p) := by
  apply ext_app
  intro e
  obtain ⟨x,k⟩ := ((uniform h).resolve_left n) e
  rw [value_comp,value_comp,comp_apply,comp_apply,show v(Y) = yc from rfl,solved h e,k,k_apply]
  rfl

theorem atBottom (j : Paired v(p)) : v(Y ◆ p) = v(BOT) := by
  apply ext_app
  intro e
  obtain ⟨x,y,i⟩ := j e
  rw [value_comp,comp_apply,bot_at,DataTerms.value_bot,i]
  exact le_antisymm (Y_le (by rw [Horn.pair_at,bot_apply,bot_apply])) (embed_bot_le _)

end Outer

end Hstar.Observation.Completion.Reflection.Work
