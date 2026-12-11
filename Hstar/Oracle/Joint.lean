module

public import Hstar.Oracle.Norm
public import Hstar.Oracle.QLess

/-!
# Joint model of the comparison oracle and code normalization

The finite approximants of `QLESS` and `NORM` vary independently. A term
projects both constants from one pair, which allows equality and order to be
transported through every context in the joint language. The code laws
here concern extensional codes of oracle-free behaviors.
-/

@[expose] public noncomputable section

namespace Hstar.JointOracle

open Observation Observation.Behavior Quoting PlotkinFlat ClosedLambda

abbrev approx := OTerm.pairApprox (QLess.approx QLess.qlessTable) Norm.approx

abbrev meaning (t : OTerm) : Completion := OTerm.osem approx t

theorem directed_approx : Directed (· ≤ ·) approx :=
  OTerm.directed_pairApprox (QLess.directed_approx _) Norm.directed_approx

theorem meaning_left (t : OTerm) :
    meaning (OTerm.replaceOracle .oracleLeft t) = QLess.meaning QLess.qlessTable t :=
  OTerm.osem_replaceOracleLeft Norm.approx t

theorem meaning_right (t : OTerm) : meaning (OTerm.replaceOracle .oracleRight t) = Norm.meaning t :=
  OTerm.osem_replaceOracleRight Norm.approx t

def qless (x y : OTerm) : OTerm := .app (.app .oracleLeft x) y

def norm (x : OTerm) : OTerm := .app .oracleRight x

def eval (x : OTerm) : OTerm := .app (.const EVAL) x

def qapp (f x : OTerm) : OTerm := norm (.app (.app (.const QAPP) f) x)

def quoteCode (x : OTerm) : OTerm := norm (.app (.const quoteFreeCode) x)

/-- The curried operator for extensional quoted application. -/
def qappOperator : OTerm :=
  .app (.const (lam3 (v2 ⋆ (cst QAPP ⋆ v1 ⋆ v0)))) .oracleRight

/-- The operator for extensional iterated quotation. -/
def quoteOperator : OTerm := .app (.const (lam2 (v1 ⋆ (cst quoteFreeCode ⋆ v0)))) .oracleRight

theorem interp_qappOperator (o : Behavior) (f x : OTerm) :
    OTerm.interp o (.app (.app qappOperator f) x) = OTerm.interp o (qapp f x) := by
  simp only [qappOperator, OTerm.interp, lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

theorem interp_quoteOperator (o : Behavior) (x : OTerm) :
    OTerm.interp o (.app quoteOperator x) = OTerm.interp o (quoteCode x) := by
  simp only [quoteOperator, OTerm.interp, lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

theorem meaning_qappOperator (f x : OTerm) : meaning (.app (.app qappOperator f) x) = meaning (qapp f x) := by
  simp only [OTerm.osem, interp_qappOperator]

theorem meaning_quoteOperator (x : OTerm) : meaning (.app quoteOperator x) = meaning (quoteCode x) := by
  simp only [OTerm.osem, interp_quoteOperator]

theorem meaning_qless (x y : Behavior) :
    meaning (qless (.const x) (.const y)) = QLess.QLESS x y :=
  meaning_left (QLess.ask x y)

theorem meaning_norm_quote (u : Term) :
    meaning (norm (.const (quote u))) = Completion.embed (QUOTE (Algebra.denote u)) :=
  (meaning_right (Norm.NORM (quote u))).trans (Norm.meaning_NORM_quote u)

theorem meaning_norm_QUOTE (x : Behavior) :
    meaning (norm (.const (QUOTE x))) = Completion.embed (QUOTE x) :=
  (meaning_right (Norm.NORM (QUOTE x))).trans (Norm.NORM_QUOTE x)

theorem meaning_eval_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QUOTE x)) : meaning (eval u) = Completion.embed x := by
  refine (OTerm.osem_app_congr directed_approx rfl (h.trans (OTerm.osem_const _).symm)).trans ?_
  rw [OTerm.osem_app_const_const, EVAL_QUOTE]

theorem meaning_eval_QUOTE (x : Behavior) : meaning (eval (.const (QUOTE x))) = Completion.embed x :=
  meaning_eval_of_eq (OTerm.osem_const _)

theorem meaning_qapp_of_eq {u v : OTerm} {f x : Behavior}
    (hf : meaning u = Completion.embed (QUOTE f)) (hx : meaning v = Completion.embed (QUOTE x)) :
    meaning (qapp u v) = Completion.embed (QUOTE (app f x)) := by
  have hraw : meaning (.app (.app (.const QAPP) u) v) =
      meaning (.const (app (app QAPP (QUOTE f)) (QUOTE x))) := by
    have hfirst := (OTerm.osem_app_congr directed_approx (f := .const QAPP) (f' := .const QAPP)
      rfl (hf.trans (OTerm.osem_const _).symm)).trans (OTerm.osem_app_const_const _ _)
    exact (OTerm.osem_app_congr directed_approx (hfirst.trans (OTerm.osem_const _).symm)
      (hx.trans (OTerm.osem_const _).symm)).trans
      ((OTerm.osem_app_const_const _ _).trans (OTerm.osem_const _).symm)
  exact (OTerm.osem_app_congr directed_approx rfl hraw).trans
    ((meaning_right (Norm.QAPP_H (QUOTE f) (QUOTE x))).trans (Norm.QAPP_H_QUOTE f x))

theorem meaning_qapp_QUOTE (f x : Behavior) :
    meaning (qapp (.const (QUOTE f)) (.const (QUOTE x))) = Completion.embed (QUOTE (app f x)) :=
  meaning_qapp_of_eq (OTerm.osem_const _) (OTerm.osem_const _)

theorem meaning_quoteCode_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QUOTE x)) :
    meaning (quoteCode u) = Completion.embed (QUOTE (QUOTE x)) := by
  have hraw := (OTerm.osem_app_congr directed_approx (f := .const quoteFreeCode) (f' := .const quoteFreeCode)
    rfl (h.trans (OTerm.osem_const _).symm)).trans
    ((OTerm.osem_app_const_const _ _).trans (OTerm.osem_const (X := approx) _).symm)
  exact (OTerm.osem_app_congr directed_approx rfl hraw).trans
    ((meaning_right (Norm.QUOTE_H (QUOTE x))).trans (Norm.QUOTE_H_QUOTE x))

theorem meaning_quoteCode_QUOTE (x : Behavior) :
    meaning (quoteCode (.const (QUOTE x))) = Completion.embed (QUOTE (QUOTE x)) :=
  meaning_quoteCode_of_eq (OTerm.osem_const _)

theorem eval_qapp_QUOTE (f x : Behavior) :
    meaning (eval (qapp (.const (QUOTE f)) (.const (QUOTE x)))) = Completion.embed (app f x) :=
  meaning_eval_of_eq (meaning_qapp_QUOTE f x)

theorem eval_quoteCode_QUOTE (x : Behavior) :
    meaning (eval (quoteCode (.const (QUOTE x)))) = Completion.embed (QUOTE x) :=
  meaning_eval_of_eq (meaning_quoteCode_QUOTE x)

/-- Quoted evaluation of an iterated quotation recovers the original code. -/
theorem qapp_eval_quoteCode_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QUOTE x)) :
    meaning (qapp (.const (QUOTE EVAL)) (quoteCode u)) = meaning u := by
  rw [meaning_qapp_of_eq (OTerm.osem_const (QUOTE EVAL)) (meaning_quoteCode_of_eq h), EVAL_QUOTE, h]

theorem qapp_identity_of_eq {u : OTerm} {x : Behavior} (h : meaning u = Completion.embed (QUOTE x)) :
    meaning (qapp (.const (QUOTE (Algebra.denote .identity))) u) = meaning u := by
  rw [meaning_qapp_of_eq (OTerm.osem_const _) h, Behavior.identity_apply, h]

/-- Lifting application to canonical codes preserves composition. -/
theorem qapp_comp_of_eq {f g u : OTerm} {a b x : Behavior}
    (hf : meaning f = Completion.embed (QUOTE a))
    (hg : meaning g = Completion.embed (QUOTE b)) (hu : meaning u = Completion.embed (QUOTE x)) :
    meaning (qapp (qapp (qapp (.const (QUOTE (Algebra.denote .b))) f) g) u) =
      meaning (qapp f (qapp g u)) := by
  rw [meaning_qapp_of_eq (meaning_qapp_of_eq (meaning_qapp_of_eq (OTerm.osem_const _) hf) hg) hu,
    meaning_qapp_of_eq hf (meaning_qapp_of_eq hg hu)]
  exact congrArg (fun y => Completion.embed (QUOTE y)) (Behavior.comp_apply a b x)

end Hstar.JointOracle
