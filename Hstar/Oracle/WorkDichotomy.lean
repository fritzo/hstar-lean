module

public import Hstar.Oracle.WorkBoundary
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder

/-! # A one-variable implication that detects the product obstruction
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
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)

def positive (f : Term) := neg (zero f)
def high (f : Term) := atom (D ◆ f) TOP

theorem positive_at (f : Term) (e : Completion) :
    Flat.Holds v(positive f) e ↔ app v(f) e ≠ bot := by
  rw [positive,neg_value,holds_neg (zero_form f),zero_at]

theorem high_at (f : Term) (e : Completion) :
    Flat.Holds v(high f) e ↔ app v(f) e ≠ bot := by
  rw [high,atom_value,holds_atom,value_comp,comp_apply,Merge.value_top,top_apply]
  exact Complement.div_top _

theorem positive_form (f : Term) : Form v(positive f) := by
  rw [positive,neg_value]
  exact (zero_form f).neg

theorem high_form (f : Term) : Form v(high f) := by
  rw [high,atom_value]
  exact Form.atom _ _

def dichotomy : Bundle :=
  [one fun f => ⟨[],seq (positive f) (high f)⟩,
   one fun f => ⟨[],seq (high f) (positive f)⟩]

theorem dichotomy_ok : Certified dichotomy := by
  refine certified_cons ?_ (certified_cons ?_ nil)
  · intro σ _
    exact (seq_iff _ _).mpr ⟨positive_form _,high_form _,fun e h =>
      (high_at _ _).mpr ((positive_at _ _).mp h)⟩
  intro σ _
  exact (seq_iff _ _).mpr ⟨high_form _,positive_form _,fun e h =>
    (positive_at _ _).mpr ((high_at _ _).mp h)⟩

namespace Square
open Twin (Two act)
def mixed : Two := fun b => if b then bot else top

theorem low : Twin.Holds v(positive I) mixed := by
  rw [positive,neg_value,zero,Twin.holds_neg (test I BOT).square,atom_value,Twin.holds_atom]
  intro h
  have k : app v(I) top = app v(BOT) top := congrFun h false
  rw [show v(I) = Completion.embed (Algebra.denote Term.identity) from rfl,identity_apply,
    bot_at,DataTerms.value_bot] at k
  exact Complement.apart k.symm

theorem mixed_not_high : ¬ Twin.Holds v(high I) mixed := by
  rw [high,atom_value,Twin.holds_atom]
  intro h
  have k : app v(D ◆ I) bot = app v(TOP) bot := congrFun h true
  rw [value_comp,comp_apply,show v(I) = Completion.embed (Algebra.denote Term.identity)
    from rfl,identity_apply,show v(D) = Completion.embed Behavior.div from rfl,
    Complement.div_zero,Merge.value_top,top_apply] at k
  exact Complement.apart k

theorem split_fails : ¬ accepts (seq (positive I) (high I)) := by
  change ¬ Twin.meaning v(push _ _)
  rw [Finite.value_push,Twin.push_iff]
  exact fun i => mixed_not_high (i.apply low)

theorem split_boundary (b : Bool) {s : Bundle} (h : Preserved s) (v : Certified s) :
    ¬ Proves (smaller b ++ (bridges ++ s)) (seq (positive I) (high I)) :=
  fun d => split_fails (sound ((missing b).append
    ((bridges_agree.model bridges_ok).append (h.model v))) d)

end Square

end Hstar.Observation.Completion.Reflection.Work
