module

public import Hstar.ClosedHeadSearch

/-!
# Deterministic growing head loops

A loop may return to the original closed head with additional arguments.
Replay with a longer stack may give an exposed lambda an argument in
place of TOP. Keep a syntactic approximation relation to account for
that substitution, and check every successor of the resulting region.
-/

@[expose] public section

namespace Hstar.GenericABind.ClosedHead

open Observation (Code)

/-- The deterministic source steps of the lambda-join fragment. Stack
administration for a code application is also allowed. -/
inductive DeterministicStep : State → State → Prop where
  | app (f x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.app f x, args) (f, x :: args)
  | codeApp (f x : Code) (args : List (Expr 0)) :
      DeterministicStep (.code (.app f x), args) (.code f, .code x :: args)
  | beta (body : Expr 1) (x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.lam body, x :: args) (body.beta x, args)
  | lambda (body : Expr 1) :
      DeterministicStep (.lam body, []) (body.beta (.code .top), [])
  | s (f g x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.code .s, f :: g :: x :: args) (.app (.app f x) (.app g x), args)
  | k (x y : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.code .k, x :: y :: args) (x, args)
  | i (x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.code .ident, x :: args) (x, args)
  | b (f g x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.code .compose, f :: g :: x :: args) (.app f (.app g x), args)
  | w (f x : Expr 0) (args : List (Expr 0)) :
      DeterministicStep (.code .copy, f :: x :: args) (.app (.app f x) x, args)

/-- A positive deterministic path that returns to the original closed head. -/
inductive ReturnsTo (t : Expr 0) : State → Prop where
  | restart {q : State} {args : List (Expr 0)} : DeterministicStep q (t, args) → ReturnsTo t q
  | step {q q' : State} : DeterministicStep q q' → ReturnsTo t q' → ReturnsTo t q

private inductive ReplacesTop : {n : Nat} → Expr n → Expr n → Prop where
  | top {n : Nat} (t : Expr n) : ReplacesTop t (.code .top)
  | code {n : Nat} (c : Code) : ReplacesTop (.code c : Expr n) (.code c)
  | var {n : Nat} (i : Fin n) : ReplacesTop (.var i) (.var i)
  | atom {n : Nat} (a : Atom) : ReplacesTop (.atom a : Expr n) (.atom a)
  | app {n : Nat} {f g x y : Expr n} :
      ReplacesTop f g → ReplacesTop x y → ReplacesTop (.app f x) (.app g y)
  | join {n : Nat} {f g x y : Expr n} :
      ReplacesTop f g → ReplacesTop x y → ReplacesTop (.join f x) (.join g y)
  | lam {n : Nat} {b c : Expr (n + 1)} :
      ReplacesTop b c → ReplacesTop (.lam b) (.lam c)
  | bind {n : Nat} {b c : Expr (n + 2)} :
      ReplacesTop b c → ReplacesTop (.bind b) (.bind c)

private theorem ReplacesTop.refl {n : Nat} (t : Expr n) : ReplacesTop t t := by
  induction t <;> constructor <;> assumption

private theorem ReplacesTop.rename {n m : Nat} {t u : Expr n} (h : ReplacesTop t u)
    (ρ : Fin n → Fin m) : ReplacesTop (t.rename ρ) (u.rename ρ) := by
  induction h generalizing m <;> constructor <;> apply_assumption

private theorem ReplacesTop.subst {n m : Nat} {t u : Expr n} (h : ReplacesTop t u)
    {σ τ : Fin n → Expr m} (hargs : ∀ i, ReplacesTop (σ i) (τ i)) :
    ReplacesTop (t.subst σ) (u.subst τ) := by
  have lift {k l : Nat} {a b : Fin k → Expr l} (h : ∀ i, ReplacesTop (a i) (b i)) :
      ∀ i, ReplacesTop (Expr.liftSub a i) (Expr.liftSub b i) :=
    fun i => Fin.cases (.var 0) (fun j => (h j).rename Fin.succ) i
  induction h generalizing m with
  | top t => exact .top (t.subst σ)
  | code c => exact .code c
  | atom a => exact .atom a
  | var i => exact hargs i
  | app _ _ hf hx => exact .app (hf hargs) (hx hargs)
  | join _ _ hf hx => exact .join (hf hargs) (hx hargs)
  | lam _ ih => exact .lam (ih (lift hargs))
  | bind _ ih => exact .bind (ih (lift (lift hargs)))

private def StackExtends (xs ys : List (Expr 0)) : Prop :=
  ∃ prefixArgs suffix, xs = prefixArgs ++ suffix ∧ List.Forall₂ ReplacesTop prefixArgs ys

private theorem StackExtends.cons {x y : Expr 0} {xs ys : List (Expr 0)}
    (h : StackExtends xs ys) (hx : ReplacesTop x y) : StackExtends (x :: xs) (y :: ys) := by
  obtain ⟨prefixArgs, suffix, rfl, hp⟩ := h
  exact ⟨x :: prefixArgs, suffix, rfl, .cons hx hp⟩

private theorem StackExtends.uncons {y : Expr 0} {xs ys : List (Expr 0)}
    (h : StackExtends xs (y :: ys)) :
    ∃ x rest, xs = x :: rest ∧ ReplacesTop x y ∧ StackExtends rest ys := by
  obtain ⟨prefixArgs, suffix, rfl, hp⟩ := h
  cases hp with
  | cons hx hs => exact ⟨_, _, rfl, hx, ⟨_, suffix, rfl, hs⟩⟩

private theorem StackExtends.nil (xs : List (Expr 0)) : StackExtends xs [] :=
  ⟨[], xs, rfl, .nil⟩

private def Below (actual symbolic : State) : Prop :=
  ReplacesTop actual.1 symbolic.1 ∧ StackExtends actual.2 symbolic.2

private theorem DeterministicStep.excludes_top {q q' : State} (h : DeterministicStep q q')
    {xs : List (Expr 0)} (hb : Below (.code .top, xs) q) : False := by
  cases h <;> cases hb.1

private theorem DeterministicStep.transfer {q q' actual actual' : State}
    (h : DeterministicStep q q') (hb : Below actual q) (hs : Step actual actual') :
    Below actual' q' := by
  obtain ⟨head, args⟩ := actual
  obtain ⟨ht, hx⟩ := hb
  cases h with
  | app =>
    cases ht with
    | app hf hy =>
      cases hs
      exact ⟨hf, hx.cons hy⟩
  | codeApp =>
    cases ht
    cases hs with
    | codeApp => exact ⟨.code _, hx.cons (.code _)⟩
    | pad _ _ short => exact (Nat.not_lt_zero _ short).elim
  | beta =>
    cases ht with
    | lam hbody =>
      obtain ⟨x, rest, rfl, harg, hrest⟩ := hx.uncons
      cases hs
      exact ⟨hbody.subst (fun _ => harg), hrest⟩
  | lambda =>
    cases ht with
    | lam hbody =>
      cases hs with
      | beta => exact ⟨hbody.subst (fun _ => .top _), .nil _⟩
      | lambda => exact ⟨hbody.subst (fun _ => .code _), .nil _⟩
  | s =>
    cases ht
    obtain ⟨f, _, rfl, hf, hx⟩ := hx.uncons
    obtain ⟨g, _, rfl, hg, hx⟩ := hx.uncons
    obtain ⟨x, _, rfl, harg, hr⟩ := hx.uncons
    cases hs with
    | s => exact ⟨.app (.app hf harg) (.app hg harg), hr⟩
    | pad _ _ short => simp only [arity, List.length_cons] at short
                       omega
  | k =>
    cases ht
    obtain ⟨x, _, rfl, harg, hr⟩ := hx.uncons
    obtain ⟨y, _, rfl, _, hr⟩ := hr.uncons
    cases hs with
    | k => exact ⟨harg, hr⟩
    | pad _ _ short => simp only [arity, List.length_cons] at short
                       omega
  | i =>
    cases ht
    obtain ⟨x, _, rfl, harg, hr⟩ := hx.uncons
    cases hs with
    | i => exact ⟨harg, hr⟩
    | pad _ _ short => simp only [arity, List.length_cons] at short
                       omega
  | b =>
    cases ht
    obtain ⟨f, _, rfl, hf, hx⟩ := hx.uncons
    obtain ⟨g, _, rfl, hg, hx⟩ := hx.uncons
    obtain ⟨x, _, rfl, harg, hr⟩ := hx.uncons
    cases hs with
    | b => exact ⟨.app hf (.app hg harg), hr⟩
    | pad _ _ short => simp only [arity, List.length_cons] at short
                       omega
  | w =>
    cases ht
    obtain ⟨f, _, rfl, hf, hx⟩ := hx.uncons
    obtain ⟨x, _, rfl, harg, hr⟩ := hx.uncons
    cases hs with
    | w => exact ⟨.app (.app hf harg) harg, hr⟩
    | pad _ _ short => simp only [arity, List.length_cons] at short
                       omega

/-- The loop may grow its stack. A later pass through an exposed lambda
may consume one of those arguments in place of TOP. -/
theorem not_reachesTop_of_deterministic_loop {t : Expr 0} (loop : ReturnsTo t (t, [])) :
    ¬ ReachesTop (t, []) := by
  let region (q : State) := ∃ symbolic, ReturnsTo t symbolic ∧ Below q symbolic
  apply not_reachesTop_of_region (region := region) ?_ ?_
    ⟨(t, []), loop, .refl t, .nil []⟩
  · rintro ⟨_, run, hb⟩
    cases run with
    | restart h | step h => exact h.excludes_top hb
  · rintro q q' ⟨_, run, hb⟩ hs
    cases run with
    | restart h => exact ⟨(t, []), loop, (h.transfer hb hs).1, .nil _⟩
    | step h rest => exact ⟨_, rest, h.transfer hb hs⟩

/-- The loop opens a lambda and returns to the original head with TOP
on the stack. Its next pass consumes that argument. -/
theorem growing_head_loop_example :
    let worker : Expr 0 := .lam (.lam (.app (.app (.var 1) (.var 1)) (.code .top)))
    ¬ ReachesTop (.app worker worker, []) := by
  apply not_reachesTop_of_deterministic_loop
  refine .step (.app _ _ _) (.step (.beta _ _ _) (.step (.lambda _) ?_))
  exact .restart (.app _ _ _)

end Hstar.GenericABind.ClosedHead
