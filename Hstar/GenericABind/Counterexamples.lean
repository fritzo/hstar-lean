module

public import Hstar.GenericABind.Contexts

/-! An applicative test cannot recognize a section at the head. A matching
retraction can recognize it, and head mismatch under lambda is unsafe as
a contextual equation. -/

@[expose] public section

namespace Hstar.GenericABind

def sectionBot (a : Nat) : Expr 0 := .app (.atom (.sec a)) (.code .bot)

def retract (a : Nat) (t : Expr 0) : Expr 0 := .app (.atom (.retract a)) t

private theorem not_exposes_bot {next last : Nat} {args : List (Expr 0)} {h : Head}
    (run : Exposes next (.code .bot) args last h) : False := by
  cases run with
  | etaCode h _ => simp [arity] at h

private theorem sectionBot_exposes {next last a : Nat} {h : Head}
    (run : Exposes next (sectionBot a) [] last h) :
    h = ⟨[], some (.sec a), [.code .bot]⟩ := by
  cases run with
  | app run =>
    cases run with
    | atom => rfl

theorem retract_sectionBot_not_converges (a next : Nat) :
    ¬ Converges next (retract a (sectionBot a)) := by
  rintro ⟨last, h, run⟩
  cases run with
  | app run =>
    cases run with
    | atom hr => cases hr a rfl
    | mismatch run hne =>
      exact hne (sectionBot_exposes run ▸ ⟨rfl, rfl⟩)
    | payload run _ hbody =>
      have eq := sectionBot_exposes run
      cases eq
      exact not_exposes_bot hbody
    | forwarding run _ hfield _ _ =>
      have eq := sectionBot_exposes run
      cases eq
      simp at hfield

theorem retract_top_converges (a next : Nat) :
    Converges next (retract a (.code .top)) :=
  ⟨next, .top, .app (.mismatch .top (by simp [Head.top, Head.matches]))⟩

/-- At a live pair, section-headed terms pass every applicative test,
including those using the pair itself as arguments. The argument context
`r [·]` still separates the section of BOT from TOP. -/
theorem local_applicative_tests_insufficient (a next : Nat) :
    (∀ args : List (Expr 0),
      (∃ last h, Exposes next (sectionBot a) args last h) ∧
      (∃ last h, Exposes next (.code .top) args last h)) ∧
    Converges next (retract a (.code .top)) ∧
    ¬ Converges next (retract a (sectionBot a)) := by
  refine ⟨?_, retract_top_converges a next, retract_sectionBot_not_converges a next⟩
  intro args
  exact ⟨⟨next, _, .app (.atom (by intro i hi; cases hi))⟩, ⟨next, _, .top⟩⟩

theorem local_context_lemma_false (a : Nat) :
    ApplicativeLess (.code .top) (sectionBot a) ∧ ¬ Less (.code .top) (sectionBot a) := by
  constructor
  · intro args _
    let next := Expr.nameBound (List.foldl Expr.app (sectionBot a) args)
    obtain ⟨last, h, hr⟩ := ((local_applicative_tests_insufficient a next).1 args).1
    exact ⟨last, h, (exposes_foldl_app (sectionBot a) args [] h).mpr (by simpa using hr)⟩
  · intro h
    let context : Context 0 0 := .appRight (.atom (.retract a)) .hole
    exact retract_sectionBot_not_converges a _ (h context (retract_top_converges a _))

/-- In an inspection of `λz. r z`, the head of z is a rigid name. -/
theorem lambda_mismatch_head (a next : Nat) :
    Exposes next (.lam (.app (.atom (.retract a)) (.var 0))) [] (next + 1)
      (Head.top.withBinder next) := by
  apply Exposes.lambda
  apply Exposes.app
  exact .mismatch (.atom (by intro i hi; cases hi)) (by simp [Head.matches])

/-- Closed source instance of rewriting the mismatch inside a lambda.
The application to the shared section must take beta before inspection. -/
def lambdaMismatchSource : Expr 0 :=
  .bind (.app (.lam (.app (.var 2) (.var 0))) (.app (.var 0) (.code .bot)))

def lambdaMismatchRewrite : Expr 0 :=
  .bind (.app (.lam (.code .top)) (.app (.var 0) (.code .bot)))

theorem lambda_mismatch_contextual_rewrite_unsound :
    ¬ Converges 0 lambdaMismatchSource ∧ Converges 0 lambdaMismatchRewrite := by
  constructor
  · rintro ⟨last, h, run⟩
    cases run with
    | bind run =>
      change Exposes 1
        (.app (.lam (.app (.atom (.retract 0)) (.var 0))) (sectionBot 0)) [] last h at run
      cases run with
      | app run =>
        cases run with
        | beta run => exact retract_sectionBot_not_converges 0 1 ⟨last, h, run⟩
  · exact ⟨1, .top, .bind (.app (.beta .top))⟩

end Hstar.GenericABind
