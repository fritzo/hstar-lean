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

def quoteCode (x : OTerm) : OTerm := norm (.app (.const QUOTE) x)

/-- The curried operator for extensional quoted application. -/
def qappOperator : OTerm :=
  .app (.const (lam3 (v2 ⋆ (cst QAPP ⋆ v1 ⋆ v0)))) .oracleRight

/-- The operator for extensional iterated quotation. -/
def quoteOperator : OTerm := .app (.const (lam2 (v1 ⋆ (cst QUOTE ⋆ v0)))) .oracleRight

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
    meaning (norm (.const (quote u))) = Completion.embed (QT (Algebra.denote u)) :=
  (meaning_right (Norm.NORM (quote u))).trans (Norm.meaning_NORM_quote u)

theorem meaning_norm_QT (x : Behavior) :
    meaning (norm (.const (QT x))) = Completion.embed (QT x) :=
  (meaning_right (Norm.NORM (QT x))).trans (Norm.NORM_QT x)

theorem meaning_eval_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QT x)) : meaning (eval u) = Completion.embed x := by
  refine (OTerm.osem_app_congr directed_approx rfl (h.trans (OTerm.osem_const _).symm)).trans ?_
  rw [OTerm.osem_app_const_const, EVAL_QT]

theorem meaning_eval_QT (x : Behavior) : meaning (eval (.const (QT x))) = Completion.embed x :=
  meaning_eval_of_eq (OTerm.osem_const _)

theorem meaning_qapp_of_eq {u v : OTerm} {f x : Behavior}
    (hf : meaning u = Completion.embed (QT f)) (hx : meaning v = Completion.embed (QT x)) :
    meaning (qapp u v) = Completion.embed (QT (app f x)) := by
  have hraw : meaning (.app (.app (.const QAPP) u) v) =
      meaning (.const (app (app QAPP (QT f)) (QT x))) := by
    have hfirst := (OTerm.osem_app_congr directed_approx (f := .const QAPP) (f' := .const QAPP)
      rfl (hf.trans (OTerm.osem_const _).symm)).trans (OTerm.osem_app_const_const _ _)
    exact (OTerm.osem_app_congr directed_approx (hfirst.trans (OTerm.osem_const _).symm)
      (hx.trans (OTerm.osem_const _).symm)).trans
      ((OTerm.osem_app_const_const _ _).trans (OTerm.osem_const _).symm)
  exact (OTerm.osem_app_congr directed_approx rfl hraw).trans
    ((meaning_right (Norm.QAPP_H (QT f) (QT x))).trans (Norm.QAPP_H_QT f x))

theorem meaning_qapp_QT (f x : Behavior) :
    meaning (qapp (.const (QT f)) (.const (QT x))) = Completion.embed (QT (app f x)) :=
  meaning_qapp_of_eq (OTerm.osem_const _) (OTerm.osem_const _)

theorem meaning_quoteCode_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QT x)) :
    meaning (quoteCode u) = Completion.embed (QT (QT x)) := by
  have hraw := (OTerm.osem_app_congr directed_approx (f := .const QUOTE) (f' := .const QUOTE)
    rfl (h.trans (OTerm.osem_const _).symm)).trans
    ((OTerm.osem_app_const_const _ _).trans (OTerm.osem_const (X := approx) _).symm)
  exact (OTerm.osem_app_congr directed_approx rfl hraw).trans
    ((meaning_right (Norm.QUOTE_H (QT x))).trans (Norm.QUOTE_H_QT x))

theorem meaning_quoteCode_QT (x : Behavior) :
    meaning (quoteCode (.const (QT x))) = Completion.embed (QT (QT x)) :=
  meaning_quoteCode_of_eq (OTerm.osem_const _)

theorem eval_qapp_QT (f x : Behavior) :
    meaning (eval (qapp (.const (QT f)) (.const (QT x)))) = Completion.embed (app f x) :=
  meaning_eval_of_eq (meaning_qapp_QT f x)

theorem eval_quoteCode_QT (x : Behavior) :
    meaning (eval (quoteCode (.const (QT x)))) = Completion.embed (QT x) :=
  meaning_eval_of_eq (meaning_quoteCode_QT x)

/-- Quoted evaluation of an iterated quotation recovers the original code. -/
theorem qapp_eval_quoteCode_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QT x)) :
    meaning (qapp (.const (QT EVAL)) (quoteCode u)) = meaning u := by
  rw [meaning_qapp_of_eq (OTerm.osem_const (QT EVAL)) (meaning_quoteCode_of_eq h), EVAL_QT, h]

theorem qapp_identity_of_eq {u : OTerm} {x : Behavior} (h : meaning u = Completion.embed (QT x)) :
    meaning (qapp (.const (QT (Algebra.denote .identity))) u) = meaning u := by
  rw [meaning_qapp_of_eq (OTerm.osem_const _) h, Behavior.identity_apply, h]

/-- Lifting application to canonical codes preserves composition. -/
theorem qapp_comp_of_eq {f g u : OTerm} {a b x : Behavior}
    (hf : meaning f = Completion.embed (QT a))
    (hg : meaning g = Completion.embed (QT b)) (hu : meaning u = Completion.embed (QT x)) :
    meaning (qapp (qapp (qapp (.const (QT (Algebra.denote .b))) f) g) u) =
      meaning (qapp f (qapp g u)) := by
  rw [meaning_qapp_of_eq (meaning_qapp_of_eq (meaning_qapp_of_eq (OTerm.osem_const _) hf) hg) hu,
    meaning_qapp_of_eq hf (meaning_qapp_of_eq hg hu)]
  exact congrArg (fun y => Completion.embed (QT y)) (Behavior.comp_apply a b x)

end Hstar.JointOracle
