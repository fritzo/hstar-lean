module

public import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Zero sets, strictness and failure of implication as native comparisons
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
open Reflection.Complement (div_top div_zero)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "div" => Completion.embed Behavior.div

theorem guarded_zero (f g : Completion) :
    (∀ x, app f x = bot → app g x = bot) ↔ g ≤ comp div f := by
  constructor
  · intro h
    apply le_of_app_le
    intro x
    rw [comp_apply]
    by_cases z : app f x = bot
    · rw [h x z]
      exact embed_bot_le _
    rw [(div_top _).mpr z]
    exact le_embed_top _
  intro h x z
  have j := app_mono h (le_refl x)
  rw [comp_apply,z,div_zero] at j
  exact le_antisymm j (embed_bot_le _)

theorem strict_div (f : Completion) : app f bot = bot ↔ f ≤ div := by
  constructor
  · intro h
    apply le_of_app_le
    intro x
    by_cases z : x = bot
    · rw [z,h]
      exact embed_bot_le _
    rw [(div_top _).mpr z]
    exact le_embed_top _
  intro h
  have j := app_mono h (le_refl bot)
  rw [div_zero] at j
  exact le_antisymm j (embed_bot_le _)

theorem zero_form (p : Term) : Form v(zero p) := by
  rw [zero,atom_value]
  exact Form.atom _ _

theorem zero_at (p : Term) (e : Completion) :
    Flat.Holds v(zero p) e ↔ app v(p) e = bot := by
  rw [zero,atom_value,holds_atom,bot_at,DataTerms.value_bot]

theorem zero_iff (f g : Term) :
    (seq (zero f) (zero g)).True ↔ v(g) ≤ v(D ◆ f) := by
  rw [seq_iff,value_comp,show v(D) = div from rfl,← guarded_zero]
  exact ⟨fun i x a => (zero_at _ _).mp (i.apply ((zero_at _ _).mpr a)),
    fun h => ⟨zero_form _,zero_form _,fun x a =>
      (zero_at _ _).mpr (h x ((zero_at _ _).mp a))⟩⟩

theorem neg_zero_iff (f : Term) :
    (truth (neg (zero f))).True ↔ ¬ (strict f).True := by
  change Form v(neg (zero f)) ∧ (∀ e, Flat.Holds v(neg (zero f)) e) ↔ ¬ app v(f) v(BOT) = v(BOT)
  rw [neg_value,DataTerms.value_bot]
  simp only [holds_neg (zero_form f),zero_at]
  constructor
  · exact fun h => h.2 bot
  intro n
  refine ⟨(zero_form f).neg,fun x z => n ?_⟩
  exact le_antisymm ((app_mono le_rfl (embed_bot_le x)).trans_eq z) (embed_bot_le _)

theorem strict_iff (f : Term) :
    (seq (zero I) (zero f)).True ↔ (strict f).True := by
  rw [zero_iff]
  have i : v(D ◆ I) = div := by
    rw [value_comp]
    apply ext_app
    intro x
    rw [comp_apply,show v(I) = Completion.embed (Algebra.denote Term.identity) from rfl,identity_apply]
    rfl
  change _ ↔ app v(f) v(BOT) = v(BOT)
  rw [i,DataTerms.value_bot,strict_div]

def zeros := both (fun f g => seq (zero f) (zero g)) (fun f g => .le g (D ◆ f))
def nonzeros := both (fun f g => bad (zero f) (zero g)) (fun f g => .nle g (D ◆ f))

theorem zeros_ok : Certified zeros := certify_both zero_iff
theorem nonzeros_ok : Certified nonzeros := certify_both (fun f g => not_congr (zero_iff f g))

def unary (p q : Term → Claim) : Bundle :=
  [one fun x => ⟨[p x],q x⟩,one fun x => ⟨[q x],p x⟩]

theorem certify_unary {p q : Term → Claim} (h : ∀ x, (p x).True ↔ (q x).True) :
    Certified (unary p q) :=
  certified_cons (fun σ => (iff_pair _ _ (h (σ 0))).1)
    (certified_cons (fun σ => (iff_pair _ _ (h (σ 0))).2) nil)

def strictness := unary (fun f => seq (zero I) (zero f)) strict ++
  unary strict (fun f => .le f D) ++
  unary (fun f => truth (neg (zero f))) (fun f => .no .strict f)

theorem strictness_ok : Certified strictness := by
  refine ((certify_unary strict_iff).append (certify_unary ?_)).append (certify_unary neg_zero_iff)
  intro f
  change app v(f) v(BOT) = v(BOT) ↔ v(f) ≤ div
  rw [DataTerms.value_bot,strict_div]

end Hstar.Observation.Completion.Reflection.Work
