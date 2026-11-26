module

public import Hstar.FlatCode

/-!
# The quoting comonad on free codes

Codes are the Scott encodings `{x} = quote x` of closed SKJ terms from
`Hstar.FlatCode`. This module defines, as SKJ behaviors,

* `EVAL : code -> any`, with `EVAL {x} = x`;
* `QAPP : code -> code -> code`, with `QAPP {f} {x} = {f x}`;
* `QUOTE : code -> code`, with `QUOTE {x} = {{x}}`;

and proves the computation equations of the quoting comonad on free codes,
Kleene's second recursion theorem, and two negative facts: quoting does not
factor through behaviors, and the co-Kleisli law `QAPP {EVAL} (QUOTE c) = c`
fails for free codes. Codes are therefore intensional here; extensional codes
need a quotient that SKJ itself cannot define.
-/

@[expose] public noncomputable section

namespace Hstar.Quoting

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat
open Hstar.ClosedLambda
open scoped Hstar.ClosedLambda

/-! ## Quotes as closed terms -/

/-- A closed term denoting `{x}`, so `{{x}} = quote (quoteTerm x)`. -/
def quoteTerm : Term → Term
  | .s => termOf qS
  | .k => termOf qK
  | .j => termOf qJ
  | .app x y => .app (.app (termOf qApp) (quoteTerm x)) (quoteTerm y)

theorem denote_quoteTerm (t : Term) : Algebra.denote (quoteTerm t) = quote t := by
  induction t with
  | s => exact denote_termOf _
  | k => exact denote_termOf _
  | j => exact denote_termOf _
  | app x y ihx ihy =>
      change app (app (Algebra.denote (termOf qApp)) (Algebra.denote (quoteTerm x)))
        (Algebra.denote (quoteTerm y)) = _
      rw [denote_termOf, ihx, ihy]
      rfl

theorem depth_le_quoteTerm (t : Term) : depth t ≤ depth (quoteTerm t) := by
  induction t with
  | s => exact Nat.zero_le _
  | k => exact Nat.zero_le _
  | j => exact Nat.zero_le _
  | app x y ihx ihy =>
      simp only [depth, quoteTerm]
      omega

/-! ## Evaluation -/

/-- `\e x y. e x (e y)`. -/
def evalNode : Behavior := lam3 (v2 ⋆ v1 ⋆ (v2 ⋆ v0))

/-- `\e c. c S K J (evalNode e)`. -/
def evalStep : Behavior :=
  lam2 (v0 ⋆ .const .s ⋆ .const .k ⋆ .const .j ⋆ (cst evalNode ⋆ v1))

/-- `EVAL {x} = x`. -/
def EVAL : Behavior := fixed evalStep

theorem EVAL_apply (c : Behavior) :
    app EVAL c = caseOf c (Algebra.denote .s) (Algebra.denote .k) (Algebra.denote .j)
      (app evalNode EVAL) := by
  have h : EVAL = app evalStep EVAL := fixed_unfold _
  conv_lhs => rw [h]
  unfold evalStep caseOf; beta

theorem evalNode_apply (e x y : Behavior) :
    app (app (app evalNode e) x) y = app (app e x) (app e y) := by
  unfold evalNode; beta

theorem EVAL_quote (t : Term) : app EVAL (quote t) = Algebra.denote t := by
  induction t with
  | s => rw [EVAL_apply, case_s]
  | k => rw [EVAL_apply, case_k]
  | j => rw [EVAL_apply, case_j]
  | app x y ihx ihy => rw [EVAL_apply, case_app, evalNode_apply, ihx, ihy]; rfl

theorem EVAL_bot : app EVAL ⊥ = ⊥ := by rw [EVAL_apply, case_bot]

/-! ## Application of codes -/

/-- `QAPP {f} {x} = {f x}`, strict in both codes. -/
def QAPP : Behavior := strictApp

theorem QAPP_quote (f x : Term) : app (app QAPP (quote f)) (quote x) = quote (.app f x) :=
  strictApp_quote f x

theorem QAPP_bot_left (b : Behavior) : app (app QAPP ⊥) b = ⊥ := strictApp_bot_left b

theorem QAPP_bot_right (f : Term) : app (app QAPP (quote f)) ⊥ = ⊥ := strictApp_bot_right f

/-- Evaluation is a homomorphism from code application to application. -/
theorem EVAL_QAPP (f x : Term) :
    app EVAL (app (app QAPP (quote f)) (quote x)) =
      app (app EVAL (quote f)) (app EVAL (quote x)) := by
  rw [QAPP_quote, EVAL_quote, EVAL_quote, EVAL_quote]; rfl

/-! ## Quoting codes -/

/-- `\r x y. qApp (qApp {qApp} (r x)) (r y)`. -/
def quoteNode : Behavior :=
  lam3 (cst qApp ⋆ (cst qApp ⋆ cst (quote (termOf qApp)) ⋆ (v2 ⋆ v1)) ⋆ (v2 ⋆ v0))

/-- `\r c. c {qS} {qK} {qJ} (quoteNode r)`. -/
def quoteStep : Behavior :=
  lam2 (v0 ⋆ cst (quote (termOf qS)) ⋆ cst (quote (termOf qK)) ⋆ cst (quote (termOf qJ))
    ⋆ (cst quoteNode ⋆ v1))

/-- `QUOTE {x} = {{x}}`. -/
def QUOTE : Behavior := fixed quoteStep

theorem QUOTE_apply (c : Behavior) :
    app QUOTE c = caseOf c (quote (termOf qS)) (quote (termOf qK)) (quote (termOf qJ))
      (app quoteNode QUOTE) := by
  have h : QUOTE = app quoteStep QUOTE := fixed_unfold _
  conv_lhs => rw [h]
  unfold quoteStep caseOf; beta

theorem quoteNode_apply (r x y : Behavior) :
    app (app (app quoteNode r) x) y =
      app (app qApp (app (app qApp (quote (termOf qApp))) (app r x))) (app r y) := by
  unfold quoteNode; beta

theorem QUOTE_quote (t : Term) : app QUOTE (quote t) = quote (quoteTerm t) := by
  induction t with
  | s => rw [QUOTE_apply, case_s]; rfl
  | k => rw [QUOTE_apply, case_k]; rfl
  | j => rw [QUOTE_apply, case_j]; rfl
  | app x y ihx ihy => rw [QUOTE_apply, case_app, quoteNode_apply, ihx, ihy]; rfl

theorem QUOTE_bot : app QUOTE ⊥ = ⊥ := by rw [QUOTE_apply, case_bot]

/-- `EVAL (QUOTE c) = c` on codes. -/
theorem EVAL_QUOTE (t : Term) : app EVAL (app QUOTE (quote t)) = quote t := by
  rw [QUOTE_quote, EVAL_quote, denote_quoteTerm]

/-- Quoting commutes with code application through the code of `qApp`. -/
theorem QUOTE_QAPP (f x : Term) :
    app QUOTE (app (app QAPP (quote f)) (quote x)) =
      app (app QAPP (app (app QAPP (quote (termOf qApp))) (app QUOTE (quote f))))
        (app QUOTE (quote x)) := by
  rw [QAPP_quote, QUOTE_quote, QUOTE_quote, QUOTE_quote, QAPP_quote, QAPP_quote]; rfl

/-! ## The recursion theorem -/

/-- `\x. g (QAPP x (QUOTE x))`. -/
def diag (g : Behavior) : Behavior := lam1 (cst g ⋆ (cst QAPP ⋆ v0 ⋆ (cst QUOTE ⋆ v0)))

/-- The fixed point `D {D}` of `g` with `D = diag g`. -/
def fixTerm (g : Behavior) : Term := .app (termOf (diag g)) (quoteTerm (termOf (diag g)))

/-- Kleene's second recursion theorem: every `g` has a term `d` with `d = g {d}`. -/
theorem denote_fixTerm (g : Behavior) :
    Algebra.denote (fixTerm g) = app g (quote (fixTerm g)) := by
  change app (Algebra.denote (termOf (diag g))) (Algebra.denote (quoteTerm _)) = _
  rw [denote_quoteTerm, denote_termOf]
  unfold diag; beta
  change app g (app (app QAPP (quote (termOf (diag g)))) (app QUOTE (quote (termOf (diag g))))) = _
  rw [QUOTE_quote, QAPP_quote]
  rfl

/-! ## Quoting is intensional -/

/-- `I I` and `I` are distinct terms with the same behavior. -/
theorem denote_identity_identity :
    Algebra.denote (.app .identity .identity) = (idB : Behavior) := id_app idB

/-- No behavior computes `{x}` from the behavior of `x`. -/
theorem not_exists_quote_behavior : ¬ ∃ q : Behavior, ∀ t, app q (Algebra.denote t) = quote t := by
  rintro ⟨q, hq⟩
  have h : quote (.app .identity .identity) = quote .identity := by
    rw [← hq, ← hq, denote_identity_identity]
  have he := congrArg (fun c => app (app eqC (quote (.app .identity .identity))) c) h
  simp [eq_quote] at he
  exact idB_ne_bot (he (by decide))

/-- The co-Kleisli law `QAPP {EVAL} (QUOTE c) = c` fails for every free code. -/
theorem QAPP_EVAL_QUOTE_ne (t : Term) :
    app (app QAPP (quote (termOf EVAL))) (app QUOTE (quote t)) ≠ quote t := by
  rw [QUOTE_quote, QAPP_quote]
  intro h
  have he := congrArg (fun c => app (app eqC (quote t)) c) h
  have hne : t ≠ .app (termOf EVAL) (quoteTerm t) := by
    intro ht
    have hd := congrArg depth ht
    have := depth_le_quoteTerm t
    simp only [depth] at hd
    omega
  simp [eq_quote, hne] at he
  exact idB_ne_bot he.symm

end Hstar.Quoting
