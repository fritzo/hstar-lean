module

public import Hstar.Oracle.WorkInternalRule
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.WorkBridge

/-! # Closed readings of order, strictness and closure
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat
open DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "V" => Term.closure
local notation "BOT" => Term.bottom

/-- Quote the arguments before negating, to express failure of the comparison
of whole functions. -/
def compare (x y : Term) : Formula :=
  .eq (K ▹ (x.join y)) (K ▹ y)

def test : Tag → Term → Formula
  | .strict, x => compare (x ▹ BOT) BOT
  | .closure, x => compare (V ▹ x) x
  | _, _ => .unit

def read : Claim → Formula
  | .eq x y => .eq (K ▹ x) (K ▹ y)
  | .le x y => compare x y
  | .nle x y => (compare x y).neg
  | .yes k x => test k x
  | .no k x => (test k x).neg

def reading : Reading where
  read := read
  signs := by
    intro x y h
    cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Exactly the fragment using the four native tests and their available signs. -/
def Supported : Claim → Prop
  | .yes k _ | .no k _ => k = .strict ∨ k = .closure
  | _ => True

theorem strict_le (x : Term) : (strict x).True ↔ (Claim.le (x ▹ BOT) BOT).True := by
  change app (value x) (value BOT) = value BOT ↔ value (x ▹ BOT) ≤ value BOT
  rw [value_app,DataTerms.value_bot]
  exact ⟨Eq.le,fun h => le_antisymm h (embed_bot_le _)⟩

theorem closure_le_self (x : Term) : (closed x).True ↔ (Claim.le (V ▹ x) x).True := by
  change app (value V) (value x) = value x ↔ value (V ▹ x) ≤ value x
  rw [value_app]
  refine ⟨Eq.le,fun h => le_antisymm h (le_of_app_le fun z => ?_)⟩
  exact (app_mono le_rfl (le_closure ..)).trans (map_closure_le ..)

def lifted := both (fun x y => (compare x y).theoremOf) Claim.le
def rejected := both (fun x y => (compare x y).neg.theoremOf) Claim.nle
def strictPair := unary strict (fun x => .le (x ▹ BOT) BOT)
def closurePair := unary closed (fun x => .le (V ▹ x) x)
def bridges := (lifted ++ rejected) ++ (strictPair ++ closurePair)

theorem comparison (x y : Term) :
    (compare x y).theoremOf.True ↔ (Claim.le x y).True := by
  rw [show (compare x y).theoremOf = seq Spell.top (compare x y).term from rfl,proof_iff]
  change (truth (Spell.atom _ _)).True ↔ value x ≤ value y
  rw [valid_atom]
  constructor
  · intro h
    have k := congrArg (fun z => app z (value BOT)) h
    change app _ _ = app _ _ at k
    rwa [constant_at,constant_at,join_value,sup_eq_right] at k
  intro h
  rw [value_app,value_app K y]
  exact congrArg (app (value K)) ((join_value ..).trans (sup_eq_right.mpr h))

theorem rejection (x y : Term) :
    (compare x y).neg.theoremOf.True ↔ (Claim.nle x y).True := by
  have a : Form (value (compare x y).term) := by
    change Form (value (Spell.atom _ _))
    rw [atom_value]
    exact Form.atom _ _
  refine (proof_iff _).trans ((valid_neg a).trans ?_)
  change (∀ e, ¬ Flat.Holds (value (Spell.atom (K ▹ x.join y) (K ▹ y))) e) ↔ ¬ value x ≤ value y
  simp only [atom_value,holds_atom,constant_at,join_value,sup_eq_right]
  exact ⟨fun h => h (value BOT),fun h _ => h⟩

theorem bridges_ok : Certified bridges :=
  ((certify_both comparison).append (certify_both rejection)).append
    ((certify_unary strict_le).append (certify_unary closure_le_self))

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
