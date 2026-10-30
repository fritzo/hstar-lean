module

public import Hstar.QuotedProjectionEvaluation

/-! # Direct interpretation of scoped de Bruijn/kappa program quotations

An environment is a function on Scott numerals. Lambda adds one entry;
kappa keeps the environment. No bracket abstraction runs on quoted syntax.
-/

@[expose] public section

namespace Hstar

namespace Expr

def environmentConsBody : Expr (Fin 3) := treeCase (.var 0) (.var 2) (.app (.var 3) (.var 0))

end Expr

namespace Term

def quotedEnvironmentCons : Term := Expr.environmentConsBody.bindFin.bindFin.bindFin.closeFin

end Term

namespace Observation.Behavior

def quotedEnvironmentCons (x env : Behavior) : Behavior := app (app (Algebra.denote .quotedEnvironmentCons) x) env

theorem quotedEnvironmentCons_zero (x env : Behavior) :
    app (quotedEnvironmentCons x env) (quoteTree (TreeCode.nat 0)) = x := by
  unfold quotedEnvironmentCons
  rw [Term.quotedEnvironmentCons, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply, Expr.environmentConsBody]
  exact Expr.eval_treeCase_leaf _ _ _ _ rfl

theorem quotedEnvironmentCons_succ (x env : Behavior) (n : Nat) :
    app (quotedEnvironmentCons x env) (quoteTree (TreeCode.nat (n + 1))) =
      app env (quoteTree (TreeCode.nat n)) := by
  unfold quotedEnvironmentCons
  rw [Term.quotedEnvironmentCons, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply, Expr.environmentConsBody]
  exact Expr.eval_treeCase_node _ _ _ _ .leaf (TreeCode.nat n) rfl

def RepresentsEnvironment {n : Nat} (env : Fin n → Behavior) (value : Behavior) : Prop :=
  ∀ v, app value (quoteTree (TreeCode.nat v.val)) = env v

theorem RepresentsEnvironment.cons {n : Nat} {env : Fin n → Behavior} {value : Behavior}
    (h : RepresentsEnvironment env value) (x : Behavior) :
    RepresentsEnvironment (Fin.cases x env) (quotedEnvironmentCons x value) := by
  intro v
  exact Fin.cases (quotedEnvironmentCons_zero x value)
    (fun i => (quotedEnvironmentCons_succ x value i.val).trans (h i)) v

end Observation.Behavior

namespace Expr

def programLambda : Expr (Fin 5) := bindFin (.app (.app (.var 5) (.var 1))
  (.app (.app (.const .quotedEnvironmentCons) (.var 0)) (.var 3)))

def programCases : List (Expr (Fin 5)) :=
  let run := fun code => .app (.app (.var 4) code) (.var 2)
  let left := run (treeLeft (.var 0))
  let right := run (treeRight (.var 0))
  [.app (.var 2) (.var 0), .const .bottom, .const .top,
   .app left right, .app (.app (.const .j) left) right,
   programLambda,
   .app (.const .k) (run (.var 0)),
   .app (.app (.const .quotedProjection) (treeLeft (.var 0))) right]

def programBody : Expr (Fin 3) :=
  treeCase (.var 1) (.const .bottom) (natCases (.var 1) programCases (.const .bottom))

end Expr

namespace Term

def quotedProgramStep : Term := Expr.programBody.bindFin.bindFin.bindFin.closeFin

def quotedProgram : Term := .app .leastFixedPoint .quotedProgramStep

end Term

namespace Observation.Behavior

def quotedProgram : Behavior := fixed (Algebra.denote .quotedProgramStep)

def programCaseEnv (value : Behavior) (k : Nat) (payload : QuotedTree) : Fin 5 → Behavior :=
  Fin.cases (quoteTree payload) (Fin.cases (quoteTree (TreeCode.nat k))
    (Fin.cases value (Fin.cases (quoteTree (TreeCode.tag k payload)) (Fin.cases quotedProgram Fin.elim0))))

theorem quotedProgramStep_apply (rec code env : Behavior) :
    app (app (app (Algebra.denote .quotedProgramStep) rec) code) env =
      Algebra.eval (Fin.cases env (Fin.cases code (Fin.cases rec Fin.elim0))) Expr.programBody := by
  rw [Term.quotedProgramStep, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem quotedProgram_node (k : Nat) (payload : QuotedTree) (value : Behavior) :
    app (app quotedProgram (quoteTree (TreeCode.tag k payload))) value =
      Algebra.eval (programCaseEnv value k payload) (Expr.programCases[k]?.getD (.const .bottom)) := by
  rw [show app quotedProgram _ = app (app (Algebra.denote .quotedProgramStep) quotedProgram) _ from
    congrArg (fun f => app f (quoteTree (TreeCode.tag k payload))) (fixed_unfold _)]
  rw [quotedProgramStep_apply, Expr.programBody,
    Expr.eval_treeCase_node _ _ _ _ (TreeCode.nat k) payload rfl,
    Expr.eval_natCases_nat _ _ _ _ k rfl]
  rfl

theorem quotedProgram_correct {n : Nat} (t : CutProgram n) (env : Fin n → Behavior) (value : Behavior)
    (h : RepresentsEnvironment env value) :
    app (app quotedProgram (quoteTree (TreeCode.program t))) value = t.denote env := by
  induction t generalizing value with
  | var v =>
    rw [TreeCode.program, quotedProgram_node]
    exact h v
  | bot => rw [TreeCode.program, quotedProgram_node]; rfl
  | top => rw [TreeCode.program, quotedProgram_node]; rfl
  | app f x hf hx =>
    rw [TreeCode.program, quotedProgram_node]
    let e := programCaseEnv value 3 (.node (TreeCode.program f) (TreeCode.program x))
    have hl := Expr.eval_treeLeft_node (.var 0) e (TreeCode.program f) (TreeCode.program x) rfl
    have hr := Expr.eval_treeRight_node (.var 0) e (TreeCode.program f) (TreeCode.program x) rfl
    change app (app (app quotedProgram (Algebra.eval e (Expr.treeLeft (.var 0)))) value)
      (app (app quotedProgram (Algebra.eval e (Expr.treeRight (.var 0)))) value) = _
    rw [hl, hr, hf env value h, hx env value h, CutProgram.denote_app]
  | join f x hf hx =>
    rw [TreeCode.program, quotedProgram_node]
    let e := programCaseEnv value 4 (.node (TreeCode.program f) (TreeCode.program x))
    have hl := Expr.eval_treeLeft_node (.var 0) e (TreeCode.program f) (TreeCode.program x) rfl
    have hr := Expr.eval_treeRight_node (.var 0) e (TreeCode.program f) (TreeCode.program x) rfl
    change Algebra.app (Algebra.app (Algebra.denote .j)
      (app (app quotedProgram (Algebra.eval e (Expr.treeLeft (.var 0)))) value))
      (app (app quotedProgram (Algebra.eval e (Expr.treeRight (.var 0)))) value) = _
    rw [hl, hr, hf env value h, hx env value h, Algebra.j_apply, CutProgram.denote_join]
  | lam b hb =>
    apply ext
    intro x
    rw [TreeCode.program, quotedProgram_node, CutProgram.denote_lam_apply]
    change app (Algebra.eval (programCaseEnv value 5 (TreeCode.program b)) Expr.programLambda) x = _
    rw [Expr.programLambda, Expr.eval_bindFin_apply]
    exact hb (Fin.cases x env) (quotedEnvironmentCons x value) (h.cons x)
  | kon b hb =>
    apply ext
    intro x
    rw [TreeCode.program, quotedProgram_node, CutProgram.denote_kon_apply]
    change Algebra.app (Algebra.app (Algebra.denote .k)
      (app (app quotedProgram (quoteTree (TreeCode.program b))) value)) x = _
    rw [Algebra.k_apply, hb env value h]
  | cut p b hb =>
    rw [TreeCode.program, quotedProgram_node]
    let e := programCaseEnv value 7 (.node (TreeCode.projection p) (TreeCode.program b))
    have hl := Expr.eval_treeLeft_node (.var 0) e (TreeCode.projection p) (TreeCode.program b) rfl
    have hr := Expr.eval_treeRight_node (.var 0) e (TreeCode.projection p) (TreeCode.program b) rfl
    change app (app (Algebra.denote .quotedProjection) (Algebra.eval e (Expr.treeLeft (.var 0))))
      (app (app quotedProgram (Algebra.eval e (Expr.treeRight (.var 0)))) value) = _
    rw [hl, hr, denote_quotedProjection, quotedProjection_correct, hb env value h, CutProgram.denote_cut]

theorem denote_quotedProgram : (Algebra.denote Term.quotedProgram : Behavior) = quotedProgram :=
  leastFixedPoint_apply _

end Observation.Behavior
end Hstar
