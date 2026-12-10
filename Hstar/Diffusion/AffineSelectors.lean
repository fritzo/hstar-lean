module

public import Hstar.Diffusion.LeafEdit
public import Hstar.RuntimeAdditivity

/-!
# Affine beta certificates for the selectors

Expanding the primitive symbols as lambda terms gives the two projections
by beta contractions whose bound variable occurs at most once. Reductions
under lambdas are allowed, so the copies of a bound variable can be erased
before applying the enclosing abstraction.
-/

@[expose] public section

namespace Hstar.LambdaKappa

/-- One affine beta contraction in an application or lambda context. -/
inductive AffineBetaStep : {n : Nat} → LambdaKappa n → LambdaKappa n → Prop
  | beta {n : Nat} {body : LambdaKappa (n + 1)} {x : LambdaKappa n}
      (affine : body.occurrences 0 ≤ 1) :
      AffineBetaStep (.app (.lam body) x) (body.substZero x)
  | left {n : Nat} {f g : LambdaKappa n} (step : AffineBetaStep f g) (x : LambdaKappa n) :
      AffineBetaStep (.app f x) (.app g x)
  | right {n : Nat} (f : LambdaKappa n) {x y : LambdaKappa n} (step : AffineBetaStep x y) :
      AffineBetaStep (.app f x) (.app f y)
  | lam {n : Nat} {x y : LambdaKappa (n + 1)} (step : AffineBetaStep x y) :
      AffineBetaStep (.lam x) (.lam y)

abbrev AffineBetaReduces {n : Nat} := Relation.ReflTransGen (@AffineBetaStep n)

/-- The lambda spelling of the first projection. -/
def lambdaK {n : Nat} : LambdaKappa n := .lam (.lam (.var 1))

/-- The lambda spelling of the second projection. -/
def lambdaF {n : Nat} : LambdaKappa n := .lam (.lam (.var 0))

/-- The lambda spelling of the substitution combinator. -/
def lambdaS : LambdaKappa 0 :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Expand each primitive combinator into lambda syntax. -/
def expandTerm : Term → LambdaKappa 0
  | .s => lambdaS
  | .k => lambdaK
  | .j => .lam (.lam (.join (.var 1) (.var 0)))
  | .app f x => .app (expandTerm f) (expandTerm x)

private theorem lambdaSK : AffineBetaReduces (.app lambdaS lambdaK) lambdaF := by
  let afterOuter : LambdaKappa 0 :=
    .lam (.lam (.app (.app lambdaK (.var 0)) (.app (.var 1) (.var 0))))
  have outer : AffineBetaStep (.app lambdaS lambdaK) afterOuter := .beta (by decide)
  have removeFirst : AffineBetaStep (n := 2) (.app lambdaK (.var 0)) (.lam (.var 1)) :=
    .beta (by decide)
  have removeSecond : AffineBetaStep (n := 2)
      (.app (.lam (.var 1)) (.app (.var 1) (.var 0))) (.var 0) := .beta (by decide)
  exact .head outer (.head (.lam (.lam (removeFirst.left _))) (.single (.lam (.lam removeSecond))))

/-- The first selector reduces to the first projection using only affine
contractions, including reductions inside abstractions. -/
theorem affine_firstSelector : AffineBetaReduces (expandTerm Term.firstSelector) lambdaK := by
  let afterFirst : LambdaKappa 0 :=
    .lam (.lam (.app (.app lambdaF (.var 0)) (.app (.var 1) (.var 0))))
  let afterSecond : LambdaKappa 0 :=
    .lam (.app (.app lambdaF (.var 0)) (.app lambdaK (.var 0)))
  have headFirst : AffineBetaStep (.app lambdaS lambdaF) afterFirst := .beta (by decide)
  have headSecond : AffineBetaStep (.app afterFirst lambdaK) afterSecond := .beta (by decide)
  have discard : AffineBetaStep (n := 1) (.app lambdaF (.var 0)) (.lam (.var 0)) :=
    .beta (by decide)
  have forward : AffineBetaStep (n := 1) (.app (.lam (.var 0)) (.app lambdaK (.var 0)))
      (.app lambdaK (.var 0)) := .beta (by decide)
  have finish : AffineBetaStep (n := 1) (.app lambdaK (.var 0)) (.lam (.var 1)) :=
    .beta (by decide)
  exact (lambdaSK.lift (fun t => .app (.app lambdaS t) lambdaK)
    (fun _ _ step => (AffineBetaStep.right lambdaS step).left lambdaK)).trans
    (.head (headFirst.left lambdaK) (.head headSecond
      (.head (.lam (discard.left _)) (.head (.lam forward) (.single (.lam finish))))))

/-- The second selector reduces to the second projection by affine contractions. -/
theorem affine_secondSelector : AffineBetaReduces (expandTerm Term.secondSelector) lambdaF := by
  have first : AffineBetaStep (.app lambdaK lambdaF) (.lam lambdaF : LambdaKappa 0) :=
    .beta (by decide)
  have second : AffineBetaStep (.app (.lam lambdaF) lambdaK) (lambdaF : LambdaKappa 0) :=
    .beta (by decide)
  exact (lambdaSK.lift (fun t => .app (.app lambdaK t) lambdaK)
    (fun _ _ step => (AffineBetaStep.right lambdaK step).left lambdaK)).trans
    (.head (first.left lambdaK) (.single second))

end Hstar.LambdaKappa
