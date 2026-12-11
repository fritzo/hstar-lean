module

public import Hstar.FlatCode

/-!
# The quoting comonad on free codes

Codes are the Scott encodings `{x} = quote x` of closed SKJ terms from
`Hstar.FlatCode`. This module defines, as SKJ behaviors,

* `EVAL : code -> any`, with `EVAL {x} = x`;
* `QAPP : code -> code -> code`, with `QAPP {f} {x} = {f x}`;
* `quoteFreeCode : code -> code`, with `quoteFreeCode {x} = {{x}}`;

and proves the computation equations of the quoting comonad on free codes,
Kleene's second recursion theorem, and two negative facts: quoting does not
factor through behaviors, and the co-Kleisli law `QAPP {EVAL} (quoteFreeCode c) = c`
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

local notation "TOP" => (Top.top : Behavior)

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

/-! ## The flat code check -/

theorem caseOf_top (s k j a : Behavior) : caseOf TOP s k j a = TOP := by
  simp only [caseOf, top_apply]

theorem beq_top (a : Term) : app (app beqC (quote a)) TOP = TOP := by
  rw [beqC_unfold]
  cases a with
  | s => rw [case_s, isS_apply, caseOf_top]
  | k => rw [case_k, isK_apply, caseOf_top]
  | j => rw [case_j, isJ_apply, caseOf_top]
  | app x y => rw [case_app, eqApp_apply, caseOf_top]

theorem eq_top (a : Term) : app (app eqC (quote a)) TOP = TOP := by
  rw [eqC_apply, beq_top, top_apply, top_apply]

/-- `\x c d. beqC c d BOT I (eqC c x (eqC d x TOP))`. -/
def clashBody : Behavior :=
  lam3 (cst beqC ⋆ v1 ⋆ v0 ⋆ cst ⊥ ⋆ cst idB ⋆ (cst eqC ⋆ v1 ⋆ v2 ⋆ (cst eqC ⋆ v0 ⋆ v2 ⋆ cst TOP)))

/-- `\x c. each (clashBody x c)`. -/
def clashRow : Behavior := lam2 (cst each ⋆ (cst clashBody ⋆ v1 ⋆ v0))

/-- `\x. each (clashRow x)` errors when `x` passes the tests of two distinct codes. -/
def clash : Behavior := lam1 (cst each ⋆ (cst clashRow ⋆ v0))

/-- `CODE1 x = x | clash x`, one round of the flat code check. -/
def CODE1 : Behavior := lam1 (.const .j ⋆ v0 ⋆ (cst clash ⋆ v0))

theorem clashBody_apply (x c d : Behavior) :
    app (app (app clashBody x) c) d =
      app (app (app (app (app beqC c) d) ⊥) idB)
        (app (app (app eqC c) x) (app (app (app eqC d) x) TOP)) := by
  unfold clashBody; beta

theorem clash_le_iff (x z : Behavior) :
    app clash x ≤ z ↔ ∀ c d, app (app (app clashBody x) (quote c)) (quote d) ≤ z := by
  have hrow (c : Behavior) : app (app clashRow x) c = app each (app (app clashBody x) c) := by
    unfold clashRow; beta
  have h : app clash x = app each (app clashRow x) := by unfold clash; beta
  simp only [h, each_le, hrow]

theorem CODE1_apply (x : Behavior) : app CODE1 x = x ⊔ app clash x := by
  unfold CODE1; beta

theorem clash_quote (a : Term) : app clash (quote a) = ⊥ := by
  refine le_bot_iff.mp ((clash_le_iff _ _).mpr fun c d => le_of_eq ?_)
  rw [clashBody_apply, beq_quote, eq_quote, eq_quote]
  by_cases hcd : c = d
  · simp [hcd, boolB, kB_apply, bot_apply]
  · simp only [hcd, decide_false, boolB_false, id_app]
    by_cases hca : c = a
    · subst hca
      simp [Ne.symm hcd, id_app, bot_apply]
    · simp [hca, bot_apply]

theorem clash_bot : app clash ⊥ = ⊥ := by
  refine le_bot_iff.mp ((clash_le_iff _ _).mpr fun c d => le_of_eq ?_)
  rw [clashBody_apply, beq_quote, eq_bot, bot_apply]
  by_cases hcd : c = d
  · simp [hcd, boolB, kB_apply, bot_apply]
  · simp [hcd, id_app]

theorem clash_pair {a b : Term} (h : a ≠ b) : app clash (quote a ⊔ quote b) = TOP := by
  refine top_le_iff.mp ?_
  have hle := (clash_le_iff (quote a ⊔ quote b) _).mp le_rfl a b
  refine le_trans ?_ hle
  rw [clashBody_apply, beq_quote]
  simp only [h, decide_false, boolB_false, id_app]
  have hb := app_mono (app_mono (le_refl (app eqC (quote b))) (le_sup_right : quote b ≤ quote a ⊔ quote b))
    (le_refl TOP)
  have ha := app_mono (app_mono (le_refl (app eqC (quote a))) (le_sup_left : quote a ≤ quote a ⊔ quote b)) hb
  refine le_trans ?_ ha
  simp [eq_quote, id_app]

/-- `CODE` raises ill-formed codes to TOP. It is the least closure above
`CODE1`; `CODE1` alone is not idempotent (`Hstar.Quoting.not_CODE1_idem`). -/
def CODE : Behavior := closure CODE1

theorem CODE_idem (x : Behavior) : app CODE (app CODE x) = app CODE x := closure_idempotent _ x

theorem le_CODE (x : Behavior) : x ≤ app CODE x := le_closure _ x

theorem CODE1_le_CODE (x : Behavior) : app CODE1 x ≤ app CODE x :=
  (app_mono le_rfl (le_CODE x)).trans (map_closure_le _ x)

theorem CODE_eq_of_CODE1 {x : Behavior} (h : app CODE1 x = x) : app CODE x = x :=
  (closure_eq_iff _ x).mpr h.le

theorem CODE_eq_top_of_CODE1 {x : Behavior} (h : app CODE1 x = TOP) : app CODE x = TOP :=
  top_le_iff.mp (h ▸ CODE1_le_CODE x)

theorem CODE_quote (a : Term) : app CODE (quote a) = quote a := by
  refine CODE_eq_of_CODE1 ?_
  rw [CODE1_apply, clash_quote, sup_bot_eq]

theorem CODE_bot : app CODE ⊥ = ⊥ := CODE_eq_of_CODE1 (by rw [CODE1_apply, clash_bot, sup_bot_eq])

theorem CODE_top : app CODE TOP = TOP := top_le_iff.mp (le_CODE _)

/-- A join of two distinct codes is ill-formed. -/
theorem CODE_pair {a b : Term} (h : a ≠ b) : app CODE (quote a ⊔ quote b) = TOP :=
  CODE_eq_top_of_CODE1 (by rw [CODE1_apply, clash_pair h, sup_top_eq])

/-! ## Quoting codes -/

/-- `\r x y. qApp (qApp {qApp} (r x)) (r y)`. -/
def quoteNode : Behavior :=
  lam3 (cst qApp ⋆ (cst qApp ⋆ cst (quote (termOf qApp)) ⋆ (v2 ⋆ v1)) ⋆ (v2 ⋆ v0))

/-- `\r c. c {qS} {qK} {qJ} (quoteNode r)`. -/
def quoteStep : Behavior :=
  lam2 (v0 ⋆ cst (quote (termOf qS)) ⋆ cst (quote (termOf qK)) ⋆ cst (quote (termOf qJ))
    ⋆ (cst quoteNode ⋆ v1))

/-- `quoteFreeCode {x} = {{x}}`. -/
def quoteFreeCode : Behavior := fixed quoteStep

theorem quoteFreeCode_apply (c : Behavior) :
    app quoteFreeCode c = caseOf c (quote (termOf qS)) (quote (termOf qK)) (quote (termOf qJ))
      (app quoteNode quoteFreeCode) := by
  have h : quoteFreeCode = app quoteStep quoteFreeCode := fixed_unfold _
  conv_lhs => rw [h]
  unfold quoteStep caseOf; beta

theorem quoteNode_apply (r x y : Behavior) :
    app (app (app quoteNode r) x) y =
      app (app qApp (app (app qApp (quote (termOf qApp))) (app r x))) (app r y) := by
  unfold quoteNode; beta

theorem quoteFreeCode_quote (t : Term) : app quoteFreeCode (quote t) = quote (quoteTerm t) := by
  induction t with
  | s => rw [quoteFreeCode_apply, case_s]; rfl
  | k => rw [quoteFreeCode_apply, case_k]; rfl
  | j => rw [quoteFreeCode_apply, case_j]; rfl
  | app x y ihx ihy => rw [quoteFreeCode_apply, case_app, quoteNode_apply, ihx, ihy]; rfl

theorem quoteFreeCode_bot : app quoteFreeCode ⊥ = ⊥ := by rw [quoteFreeCode_apply, case_bot]

/-- `EVAL (quoteFreeCode c) = c` on codes. -/
theorem EVAL_quoteFreeCode (t : Term) : app EVAL (app quoteFreeCode (quote t)) = quote t := by
  rw [quoteFreeCode_quote, EVAL_quote, denote_quoteTerm]

/-- Quoting commutes with code application through the code of `qApp`. -/
theorem quoteFreeCode_QAPP (f x : Term) :
    app quoteFreeCode (app (app QAPP (quote f)) (quote x)) =
      app (app QAPP (app (app QAPP (quote (termOf qApp))) (app quoteFreeCode (quote f))))
        (app quoteFreeCode (quote x)) := by
  rw [QAPP_quote, quoteFreeCode_quote, quoteFreeCode_quote, quoteFreeCode_quote, QAPP_quote, QAPP_quote]; rfl

/-! ## The recursion theorem -/

/-- `\x. g (QAPP x (quoteFreeCode x))`. -/
def diag (g : Behavior) : Behavior := lam1 (cst g ⋆ (cst QAPP ⋆ v0 ⋆ (cst quoteFreeCode ⋆ v0)))

/-- The fixed point `D {D}` of `g` with `D = diag g`. -/
def fixTerm (g : Behavior) : Term := .app (termOf (diag g)) (quoteTerm (termOf (diag g)))

/-- Kleene's second recursion theorem: every `g` has a term `d` with `d = g {d}`. -/
theorem denote_fixTerm (g : Behavior) :
    Algebra.denote (fixTerm g) = app g (quote (fixTerm g)) := by
  change app (Algebra.denote (termOf (diag g))) (Algebra.denote (quoteTerm _)) = _
  rw [denote_quoteTerm, denote_termOf]
  unfold diag; beta
  change app g (app (app QAPP (quote (termOf (diag g)))) (app quoteFreeCode (quote (termOf (diag g))))) = _
  rw [quoteFreeCode_quote, QAPP_quote]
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
  simp only [eq_quote, ↓reduceIte, left_eq_ite_iff] at he
  exact idB_ne_bot (he (by decide))

/-- The co-Kleisli law `QAPP {EVAL} (quoteFreeCode c) = c` fails for every free code. -/
theorem QAPP_EVAL_quoteFreeCode_ne (t : Term) :
    app (app QAPP (quote (termOf EVAL))) (app quoteFreeCode (quote t)) ≠ quote t := by
  rw [quoteFreeCode_quote, QAPP_quote]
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
