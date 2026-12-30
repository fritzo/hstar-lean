module

public import Hstar.Oracle.WorkZero
import Hstar.Oracle.CompletedOrder

/-! # Positive and signed interfaces to observation order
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

theorem valid_atom (x y : Term) : (truth (atom x y)).True ↔ v(x) = v(y) :=
  (proof_iff _).symm.trans (Exchange.key_iff x y)

theorem valid_order (x y : Term) : (truth (order x y)).True ↔ v(x) ≤ v(y) := by
  rw [order,valid_atom,join_value,sup_eq_right]

theorem valid_zero (x : Term) : (truth (zero x)).True ↔ v(x) = v(BOT) := valid_atom _ _

theorem order_at (x y : Term) (e : Completion) :
    Flat.Holds v(order x y) e ↔ app v(x) e ≤ app v(y) e := by
  rw [order,atom_value,holds_atom,join_value,sup_app,sup_eq_right]

theorem order_form (x y : Term) : Form v(order x y) := by
  rw [order,atom_value]
  exact Form.atom _ _

theorem constant_at (x : Term) (e : Completion) : app v(K ▹ x) e = v(x) := by
  rw [value_app]
  exact k_apply _ _

theorem valid_neg {p : Term} (i : Form v(p)) :
    (truth (neg p)).True ↔ ∀ e, ¬ Flat.Holds v(p) e := by
  change Form v(neg p) ∧ (∀ e, Flat.Holds v(neg p) e) ↔ _
  rw [neg_value]
  simp only [holds_neg i]
  exact ⟨And.right,fun h => ⟨i.neg,h⟩⟩

/-- Failure at some input becomes uniform failure after quoting both programs as constants. -/
theorem constant_failure (x y : Term) :
    (truth (neg (order (K ▹ x) (K ▹ y)))).True ↔ ¬ v(x) ≤ v(y) := by
  rw [valid_neg (order_form _ _)]
  simp only [order_at,constant_at]
  exact ⟨fun i => i v(x),fun i _ => i⟩

theorem uniform_failure {x y : Term} (i : (truth (neg (order x y))).True) :
    ¬ v(x) ≤ v(y) :=
  fun h => (valid_neg (order_form x y)).mp i v(x) (((valid_order x y).mpr h).2 _)

def equality := both (fun x y => seq T (atom x y)) Claim.eq
def positiveOrder := both (fun x y => seq T (order x y)) Claim.le
def signedOrder := both (fun x y => bad T (order x y)) Claim.nle
def constantOrder := both (fun x y => seq T (neg (order (K ▹ x) (K ▹ y)))) Claim.nle

theorem equality_ok : Certified equality := certify_both Exchange.key_iff
theorem positiveOrder_ok : Certified positiveOrder :=
  certify_both fun x y => (proof_iff _).trans (valid_order x y)
theorem signedOrder_ok : Certified signedOrder :=
  certify_both fun x y => not_congr ((proof_iff _).trans (valid_order x y))
theorem constantOrder_ok : Certified constantOrder :=
  certify_both fun x y => (proof_iff _).trans (constant_failure x y)

def validOrder := both (fun x y => truth (order x y)) Claim.le ++
  both (fun x y => truth (atom x y)) Claim.eq ++
  unary (fun f => truth (atom (V ▹ f) f)) closed ++
  unary (fun f => truth (zero (f ▹ BOT))) strict ++
  unary (fun f => seq T f) truth

theorem validOrder_ok : Certified validOrder := by
  refine ((((certify_both valid_order).append (certify_both valid_atom)).append
    (certify_unary ?_)).append (certify_unary ?_)).append (certify_unary proof_iff)
  · intro f
    rw [valid_atom,value_app]
    rfl
  intro f
  rw [valid_zero,value_app]
  rfl

def signedValid := both (fun x y => falsehood (order x y)) Claim.nle ++
  unary (fun f => falsehood (atom (V ▹ f) f)) (fun f => .no .closure f) ++
  unary (fun f => falsehood (zero (f ▹ BOT))) (fun f => .no .strict f) ++
  unary (fun f => bad T f) falsehood

theorem signedValid_ok : Certified signedValid := by
  refine (((certify_both (p := fun x y => falsehood (order x y)) (q := Claim.nle)
    (fun x y => not_congr (valid_order x y))).append (certify_unary ?_)).append
    (certify_unary ?_)).append (certify_unary fun f => not_congr (proof_iff f))
  · intro f
    apply not_congr (a := (truth (atom (V ▹ f) f)).True)
    rw [valid_atom,value_app]
    rfl
  intro f
  apply not_congr (a := (truth (zero (f ▹ BOT))).True)
  rw [valid_zero,value_app]
  rfl

end Hstar.Observation.Completion.Reflection.Work
