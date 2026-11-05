module

public import Hstar.Syntax
public import Aesop.BuiltinRules
public import Batteries.Data.List.Basic
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToDual

/-!
# Finite head observations

The observation language adds bottom/top instrumentation and I/B/W machine
abbreviations to SKJ syntax. Success is an inductively witnessed head computation, so every
successful observation is finite. Join chooses a branch when it reaches the
head; it does not distribute through arbitrary argument positions.

`Converges` tests a term with finitely many TOP arguments, following the
solvability observations used in the earlier Coq development. Constant and
abbreviation elimination is proved in `Hstar.Constants`; comparison with the
earlier Coq presentation remains a separate obligation.
-/

@[expose] public section

namespace Hstar.Observation

/-- Closed terms with explicit observation constants. -/
inductive Code where
  | s | k | j | ident | compose | copy | bot | top
  | app : Code → Code → Code
  deriving DecidableEq, Repr

namespace Code

def ofTerm : Term → Code
  | .s => .s
  | .k => .k
  | .j => .j
  | .app f x => .app (ofTerm f) (ofTerm x)

def identity : Code := .app (.app .s .k) .k
def join (x y : Code) : Code := .app (.app .j x) y

end Code

/-- A finite successful head computation with the given argument stack. -/
inductive Succeeds : Code → List Code → Prop where
  | top (args : List Code) : Succeeds .top args
  | app {f x : Code} {args : List Code} :
      Succeeds f (x :: args) → Succeeds (.app f x) args
  | s {f g x : Code} {args : List Code} :
      Succeeds (.app (.app f x) (.app g x)) args →
      Succeeds .s (f :: g :: x :: args)
  | k {x y : Code} {args : List Code} :
      Succeeds x args → Succeeds .k (x :: y :: args)
  | i {x : Code} {args : List Code} :
      Succeeds x args → Succeeds .ident (x :: args)
  | b {f g x : Code} {args : List Code} :
      Succeeds (.app f (.app g x)) args → Succeeds .compose (f :: g :: x :: args)
  | w {f x : Code} {args : List Code} :
      Succeeds (.app (.app f x) x) args → Succeeds .copy (f :: x :: args)
  | j_left {x y : Code} {args : List Code} :
      Succeeds x args → Succeeds .j (x :: y :: args)
  | j_right {x y : Code} {args : List Code} :
      Succeeds y args → Succeeds .j (x :: y :: args)

@[simp] theorem succeeds_app (f x : Code) (args : List Code) :
    Succeeds (.app f x) args ↔ Succeeds f (x :: args) := by
  constructor
  · intro h; cases h with | app h => exact h
  · exact .app

@[simp] theorem succeeds_s (f g x : Code) (args : List Code) :
    Succeeds .s (f :: g :: x :: args) ↔
      Succeeds (.app (.app f x) (.app g x)) args := by
  constructor
  · intro h; cases h with | s h => exact h
  · exact .s

@[simp] theorem succeeds_k (x y : Code) (args : List Code) :
    Succeeds .k (x :: y :: args) ↔ Succeeds x args := by
  constructor
  · intro h; cases h with | k h => exact h
  · exact .k

@[simp] theorem succeeds_i (x : Code) (args : List Code) :
    Succeeds .ident (x :: args) ↔ Succeeds x args := by
  constructor
  · intro h; cases h with | i h => exact h
  · exact .i

@[simp] theorem succeeds_b (f g x : Code) (args : List Code) :
    Succeeds .compose (f :: g :: x :: args) ↔ Succeeds (.app f (.app g x)) args := by
  constructor
  · intro h; cases h with | b h => exact h
  · exact .b

@[simp] theorem succeeds_w (f x : Code) (args : List Code) :
    Succeeds .copy (f :: x :: args) ↔ Succeeds (.app (.app f x) x) args := by
  constructor
  · intro h; cases h with | w h => exact h
  · exact .w

@[simp] theorem succeeds_j (x y : Code) (args : List Code) :
    Succeeds .j (x :: y :: args) ↔ Succeeds x args ∨ Succeeds y args := by
  constructor
  · intro h
    cases h with
    | j_left h => exact Or.inl h
    | j_right h => exact Or.inr h
  · rintro (h | h)
    · exact .j_left h
    · exact .j_right h

@[simp] theorem not_succeeds_bot (args : List Code) : ¬ Succeeds .bot args := by
  intro h
  cases h

@[simp] theorem succeeds_identity (x : Code) (args : List Code) :
    Succeeds .identity (x :: args) ↔ Succeeds x args := by
  simp only [Code.identity, succeeds_app, succeeds_s, succeeds_k]

@[simp] theorem succeeds_join (x y : Code) (args : List Code) :
    Succeeds (.join x y) args ↔ Succeeds x args ∨ Succeeds y args := by
  simp only [Code.join, succeeds_app, succeeds_j]

/-- Syntactically adding information, including replacing a subterm by TOP. -/
inductive Info : Code → Code → Prop where
  | refl (x : Code) : Info x x
  | bot (x : Code) : Info .bot x
  | top (x : Code) : Info x .top
  | app {f g x y : Code} : Info f g → Info x y → Info (.app f x) (.app g y)

/-- Head success is monotone when information is added to the term and stack. -/
theorem Succeeds.mono {t : Code} {args : List Code} (h : Succeeds t args) :
    ∀ {u rest}, Info t u → List.Forall₂ Info args rest → Succeeds u rest := by
  induction h with
  | top args =>
    intro u rest ht _
    cases ht with
    | refl => exact .top _
    | top => exact .top _
  | app h ih =>
    intro u rest ht hs
    cases ht with
    | refl => exact .app (ih (.refl _) (.cons (.refl _) hs))
    | top => exact .top _
    | app hf hx => exact .app (ih hf (.cons hx hs))
  | s h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hg hs =>
          cases hs with
          | cons hx hs => exact .s (ih (.app (.app hf hx) (.app hg hx)) hs)
  | k h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hx hs =>
        cases hs with
        | cons _ hs => exact .k (ih hx hs)
  | i h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hx hs => exact .i (ih hx hs)
  | b h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hg hs =>
          cases hs with
          | cons hx hs => exact .b (ih (.app hf (.app hg hx)) hs)
  | w h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hx hs => exact .w (ih (.app (.app hf hx) hx) hs)
  | j_left h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons hx hs =>
        cases hs with
        | cons _ hs => exact .j_left (ih hx hs)
  | j_right h ih =>
    intro u rest ht hs
    cases ht with
    | top => exact .top _
    | refl =>
      cases hs with
      | cons _ hs =>
        cases hs with
        | cons hy hs => exact .j_right (ih hy hs)

/-- Success persists after any additional arguments: TOP absorbs the suffix. -/
theorem Succeeds.append {t : Code} {args : List Code} (h : Succeeds t args)
    (rest : List Code) : Succeeds t (args ++ rest) := by
  induction h with
  | top => exact .top _
  | app _ ih => exact .app ih
  | s _ ih => exact .s ih
  | k _ ih => exact .k ih
  | i _ ih => exact .i ih
  | b _ ih => exact .b ih
  | w _ ih => exact .w ih
  | j_left _ ih => exact .j_left ih
  | j_right _ ih => exact .j_right ih

theorem info_top_stack (args : List Code) :
    List.Forall₂ Info args (List.replicate args.length .top) := by
  induction args with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.top x) ih

/-- An arbitrary successful test can be replaced by a test with TOP arguments. -/
theorem Succeeds.top_stack {t : Code} {args : List Code} (h : Succeeds t args) :
    Succeeds t (List.replicate args.length .top) :=
  h.mono (.refl t) (info_top_stack args)

/-- Solvability by a finite sequence of TOP arguments. -/
def Converges (t : Code) : Prop := ∃ n : Nat, Succeeds t (List.replicate n .top)

theorem converges_iff_exists_stack (t : Code) :
    Converges t ↔ ∃ args, Succeeds t args := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, hn⟩
  · rintro ⟨args, h⟩
    exact ⟨args.length, h.top_stack⟩

@[simp] theorem not_converges_bot : ¬ Converges .bot := by
  rintro ⟨_, h⟩
  exact not_succeeds_bot _ h

theorem converges_top : Converges .top := ⟨0, .top []⟩

theorem converges_identity : Converges .identity :=
  ⟨1, (succeeds_identity .top []).mpr (.top [])⟩

/-- The intended DIV trace profile: insert finitely many TOP probes before args.
This is a specification; a finite SKJ implementation still needs to be proved. -/
def DivTrace (t : Code) (args : List Code) : Prop :=
  ∃ n : Nat, Succeeds t (List.replicate n .top ++ args)

/-- DIV's intended profile is independent of its remaining argument stack. -/
theorem divTrace_iff_converges (t : Code) (args : List Code) :
    DivTrace t args ↔ Converges t := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨_, h.top_stack⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h.append args⟩

/-- Exactly two profiles are possible: every trace succeeds, or none does. -/
theorem divTrace_two_profiles (t : Code) :
    (∀ args, DivTrace t args) ∨ (∀ args, ¬ DivTrace t args) := by
  by_cases h : Converges t
  · exact Or.inl (fun args => (divTrace_iff_converges t args).mpr h)
  · exact Or.inr (fun args ht => h ((divTrace_iff_converges t args).mp ht))

end Hstar.Observation
