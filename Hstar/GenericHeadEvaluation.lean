module

public import Hstar.GenericHeadTests

/-!
# A bounded evaluator producing generic head certificates

`none` means that this fuel bound did not decide the test. Successful
results carry the existing symbolic replay semantics; no inference of
divergence is made from exhausted fuel.
-/

@[expose] public section

namespace Hstar.Observation.HeadExpr

def reduceHead {α : Type} : Nat → HeadExpr α → List (HeadExpr α) → Option (HeadResult α)
  | 0, _, _ => none
  | _ + 1, .var a, args => some (.var a args)
  | fuel + 1, .app f x, args => reduceHead fuel f (x :: args)
  | _ + 1, .const .top, _ => some .top
  | fuel + 1, .const (.app f x), args => reduceHead fuel (.const f) (.const x :: args)
  | fuel + 1, .const .s, f :: g :: x :: args =>
      reduceHead fuel (.app (.app f x) (.app g x)) args
  | fuel + 1, .const .k, x :: _ :: args => reduceHead fuel x args
  | fuel + 1, .const .ident, x :: args => reduceHead fuel x args
  | fuel + 1, .const .compose, f :: g :: x :: args =>
      reduceHead fuel (.app f (.app g x)) args
  | fuel + 1, .const .copy, f :: x :: args => reduceHead fuel (.app (.app f x) x) args
  | fuel + 1, .const .j, x :: y :: args =>
      match reduceHead fuel x args with
      | some result => some result
      | none => reduceHead fuel y args
  | _, .const _, _ => none

theorem reduceHead_sound {α : Type} (fuel : Nat) (t : HeadExpr α) (args : List (HeadExpr α))
    (result : HeadResult α) (h : reduceHead fuel t args = some result) :
    HeadExposure t args result := by
  induction fuel generalizing t args with
  | zero => cases h
  | succ fuel ih =>
    cases t with
    | var a =>
      have hr : HeadResult.var a args = result := Option.some.inj h
      subst result
      exact .var a args
    | app f x => exact .app (ih f (x :: args) h)
    | const t =>
      cases t with
      | bot => cases h
      | top =>
        have hr : HeadResult.top = result := Option.some.inj h
        subst result
        exact .top args
      | app f x => exact .constApp (ih (.const f) (.const x :: args) h)
      | s =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args => exact .s (ih _ _ h)
      | k =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args => exact .k (ih x args h)
      | ident =>
        cases args with
        | nil => cases h
        | cons x args => exact .i (ih x args h)
      | compose =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args => exact .b (ih _ _ h)
      | copy =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons x args => exact .w (ih _ _ h)
      | j =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args =>
            cases hx : reduceHead fuel x args with
            | none =>
              have hy : reduceHead fuel y args = some result := by
                simpa only [reduceHead, hx] using h
              exact .jRight (ih y args hy)
            | some r =>
              have hr : r = result := by simpa only [reduceHead, hx, Option.some.injEq] using h
              subst r
              exact .jLeft (ih x args hx)

def checkHead {α : Type} (fuel probes : Nat) (t : HeadExpr α) : Option Bool :=
  (reduceHead fuel (t.mapVars (Sum.inl : α → α ⊕ Fin probes))
    (List.ofFn (fun i : Fin probes => HeadExpr.var (Sum.inr i)))).map HeadResult.testPasses

theorem checkHead_certificate {α : Type} (fuel probes : Nat) (t : HeadExpr α) (passed : Bool)
    (h : checkHead fuel probes t = some passed) :
    ∃ result, HeadTest t probes result ∧ result.testPasses = passed := by
  unfold checkHead at h
  cases hr : reduceHead fuel (t.mapVars (Sum.inl : α → α ⊕ Fin probes))
      (List.ofFn (fun i : Fin probes => HeadExpr.var (Sum.inr i))) with
  | none => simp only [hr, Option.map_none] at h; cases h
  | some result =>
    refine ⟨result, reduceHead_sound fuel _ _ result hr, ?_⟩
    simpa only [hr, Option.map_some, Option.some.injEq] using h

theorem checkHead_true_sound {α : Type} (fuel probes : Nat) (t : HeadExpr α)
    (h : checkHead fuel probes t = some true) (env : α → Behavior) : t.eval env ≠ ⊥ := by
  obtain ⟨result, hr, hp⟩ := checkHead_certificate fuel probes t true h
  exact hr.pass_sound hp env

theorem checkHead_false_bot {α : Type} (fuel probes : Nat) (t : HeadExpr α)
    (h : checkHead fuel probes t = some false) (hj : t.joinFree = true) :
    t.eval (fun _ => ⊥) = ⊥ := by
  obtain ⟨result, hr, hp⟩ := checkHead_certificate fuel probes t false h
  cases result with
  | top => cases hp
  | var a args =>
    cases a with
    | inl payload => exact hr.fail_bot hj
    | inr probe => cases hp

end Hstar.Observation.HeadExpr
