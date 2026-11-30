module

public import Hstar.Behavior
public import Mathlib.Tactic.ToAdditive
import Hstar.Constants
import Mathlib.Data.List.OfFn

/-!
# Exposing a finite head observation with symbolic arguments

Replace TOP probes by distinct variables and replay a successful head
computation until it reaches either a genuine TOP or a symbolic variable.
The result is valid at every semantic environment. This extracts the head
information needed for SEMI's repair lemma without full Böhm normalization.
-/

@[expose] public section

namespace Hstar.Observation

inductive HeadExpr (α : Type) where
  | var : α → HeadExpr α
  | const : Code → HeadExpr α
  | app : HeadExpr α → HeadExpr α → HeadExpr α

namespace Behavior

def applyList (f : Behavior) : List Behavior → Behavior
  | [] => f
  | x :: xs => applyList (app f x) xs

/-- `applyList` is a left fold of application, so Mathlib's `List.foldl`
lemmas transfer to it. -/
theorem applyList_eq_foldl (f : Behavior) (xs : List Behavior) :
    applyList f xs = xs.foldl app f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem applyList_append (f : Behavior) (xs ys : List Behavior) :
    applyList f (xs ++ ys) = applyList (applyList f xs) ys := by
  simp only [applyList_eq_foldl, List.foldl_append]

theorem applyList_snoc (f x : Behavior) (xs : List Behavior) :
    applyList f (xs ++ [x]) = app (applyList f xs) x := by
  simp only [applyList_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Behaviors agreeing after every finite argument vector are equal. -/
theorem eq_of_applyList_ofFn (n : Nat) (f g : Behavior)
    (h : ∀ inputs : Fin n → Behavior, applyList f (List.ofFn inputs) =
      applyList g (List.ofFn inputs)) : f = g := by
  induction n generalizing f g with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply ext
    intro x
    apply ih
    intro inputs
    simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, applyList] using
      h (Fin.cases x inputs)

theorem applyList_mono {f g : Behavior} (h : f ≤ g) (xs : List Behavior) :
    applyList f xs ≤ applyList g xs := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x xs ih => exact ih (app_mono h le_rfl)

theorem applyList_top (xs : List Behavior) : applyList ⊤ xs = ⊤ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [applyList, top_apply, ih]

theorem applyList_bot (xs : List Behavior) : applyList ⊥ xs = ⊥ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [applyList, bot_apply, ih]

theorem applyList_bot_le (f : Behavior) (xs : List Behavior) :
    applyList f (List.replicate xs.length ⊥) ≤ applyList f xs := by
  induction xs generalizing f with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact (ih (app f ⊥)).trans (applyList_mono (app_mono le_rfl _root_.bot_le) xs)

end Behavior

namespace HeadExpr

def eraseTop {α : Type} : HeadExpr α → Code
  | .var _ => .top
  | .const t => t
  | .app f x => .app f.eraseTop x.eraseTop

def eval {α : Type} (env : α → Behavior) : HeadExpr α → Behavior
  | .var a => env a
  | .const t => Behavior.ofCode t
  | .app f x => Behavior.app (f.eval env) (x.eval env)

def evalStack {α : Type} (env : α → Behavior) (f : HeadExpr α) (args : List (HeadExpr α)) :
    Behavior := Behavior.applyList (f.eval env) (args.map (eval env))

/-- Rename the variables of a head expression. -/
def rename {α β : Type} (f : α → β) : HeadExpr α → HeadExpr β
  | .var v => .var (f v)
  | .const t => .const t
  | .app g x => .app (g.rename f) (x.rename f)

theorem eval_rename {α β : Type} (f : α → β) (env : β → Behavior) (t : HeadExpr α) :
    (t.rename f).eval env = t.eval (fun v => env (f v)) := by
  induction t with
  | var | const => rfl
  | app f x ihf ihx => exact congrArg₂ Behavior.app ihf ihx

theorem eraseTop_rename {α β : Type} (t : HeadExpr α) (f : α → β) :
    (t.rename f).eraseTop = t.eraseTop := by
  induction t with
  | var | const => rfl
  | app f x ihf ihx => exact congrArg₂ Code.app ihf ihx

end HeadExpr

inductive HeadResult (α : Type) where
  | top : HeadResult α
  | var : α → List (HeadExpr α) → HeadResult α

def HeadResult.eval {α : Type} (env : α → Behavior) : HeadResult α → Behavior
  | .top => ⊤
  | .var a args => HeadExpr.evalStack env (.var a) args

inductive HeadExposure {α : Type} : HeadExpr α → List (HeadExpr α) → HeadResult α → Prop where
  | top (args) : HeadExposure (.const .top) args .top
  | var (a args) : HeadExposure (.var a) args (.var a args)
  | app {f x args result} : HeadExposure f (x :: args) result → HeadExposure (.app f x) args result
  | constApp {f x args result} : HeadExposure (.const f) (.const x :: args) result →
      HeadExposure (.const (.app f x)) args result
  | s {f g x args result} : HeadExposure (.app (.app f x) (.app g x)) args result →
      HeadExposure (.const .s) (f :: g :: x :: args) result
  | k {x y args result} : HeadExposure x args result →
      HeadExposure (.const .k) (x :: y :: args) result
  | i {x args result} : HeadExposure x args result → HeadExposure (.const .ident) (x :: args) result
  | b {f g x args result} : HeadExposure (.app f (.app g x)) args result →
      HeadExposure (.const .compose) (f :: g :: x :: args) result
  | w {f x args result} : HeadExposure (.app (.app f x) x) args result →
      HeadExposure (.const .copy) (f :: x :: args) result
  | jLeft {x y args result} : HeadExposure x args result →
      HeadExposure (.const .j) (x :: y :: args) result
  | jRight {x y args result} : HeadExposure y args result →
      HeadExposure (.const .j) (x :: y :: args) result

namespace HeadExposure

theorem sound {α : Type} {t : HeadExpr α} {args : List (HeadExpr α)} {result : HeadResult α}
    (h : HeadExposure t args result) (env : α → Behavior) :
    result.eval env ≤ t.evalStack env args := by
  have hs (f g x : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .s) f) g) x =
        Behavior.app (Behavior.app f x) (Behavior.app g x) := Algebra.s_apply _ _ _
  have hk (x y : Behavior) :
      Behavior.app (Behavior.app (Behavior.ofCode .k) x) y = x := Algebra.k_apply _ _
  have hi (x : Behavior) : Behavior.app (Behavior.ofCode .ident) x = x := by
    rw [Behavior.primitive_i_eq]
    exact Behavior.identity_apply x
  have hb (f g x : Behavior) :
      Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .compose) f) g) x =
        Behavior.app f (Behavior.app g x) := by
    rw [Behavior.primitive_b_eq]
    exact Algebra.b_apply _ _ _
  have hw (f x : Behavior) :
      Behavior.app (Behavior.app (Behavior.ofCode .copy) f) x =
        Behavior.app (Behavior.app f x) x := by
    rw [Behavior.primitive_w_eq]
    exact Algebra.w_apply _ _
  have hj (x y : Behavior) : Behavior.app (Behavior.app (Behavior.ofCode .j) x) y = x ⊔ y :=
    Algebra.j_apply _ _
  induction h with
  | top args => exact (Behavior.applyList_top _).symm.le
  | var => exact le_rfl
  | app _ ih => exact ih
  | constApp _ ih => exact ih
  | s _ ih =>
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hs] using ih
  | k _ ih =>
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hk] using ih
  | i _ ih =>
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hi] using ih
  | b _ ih =>
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hb] using ih
  | w _ ih =>
    simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hw] using ih
  | jLeft _ ih =>
    simp only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hj]
    exact ih.trans (Behavior.applyList_mono le_sup_left _)
  | jRight _ ih =>
    simp only [HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList, hj]
    exact ih.trans (Behavior.applyList_mono le_sup_right _)

/-- Any finite successful computation can be replayed with symbolic TOP probes. -/
theorem of_within {α : Type} (fuel : Nat) :
    ∀ (t : HeadExpr α) (args : List (HeadExpr α)),
      Within fuel t.eraseTop (args.map HeadExpr.eraseTop) → ∃ result, HeadExposure t args result := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t args h
    cases t with
    | var a => exact ⟨_, .var a args⟩
    | app f x =>
      cases h with
      | app h =>
        obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) f (x :: args) h
        exact ⟨result, .app hr⟩
    | const t =>
      cases t with
      | app f x =>
        cases h with
        | app h =>
          obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) (.const f) (.const x :: args) h
          exact ⟨result, .constApp hr⟩
      | top => exact ⟨_, .top args⟩
      | bot => cases h
      | s =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args =>
              cases h with
              | s h =>
                obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) (.app (.app f x) (.app g x)) args h
                exact ⟨result, .s hr⟩
      | k =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args =>
            cases h with
            | k h =>
              obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) x args h
              exact ⟨result, .k hr⟩
      | ident =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases h with
          | i h =>
            obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) x args h
            exact ⟨result, .i hr⟩
      | compose =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args =>
              cases h with
              | b h =>
                obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) (.app f (.app g x)) args h
                exact ⟨result, .b hr⟩
      | copy =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons x args =>
            cases h with
            | w h =>
              obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) (.app (.app f x) x) args h
              exact ⟨result, .w hr⟩
      | j =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args =>
            cases h with
            | j_left h =>
              obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) x args h
              exact ⟨result, .jLeft hr⟩
            | j_right h =>
              obtain ⟨result, hr⟩ := ih _ (Nat.lt_succ_self _) y args h
              exact ⟨result, .jRight hr⟩

theorem of_succeeds {α : Type} {t : HeadExpr α} {args : List (HeadExpr α)}
    (h : Succeeds t.eraseTop (args.map HeadExpr.eraseTop)) :
    ∃ result, HeadExposure t args result := by
  obtain ⟨fuel, hfuel⟩ := h.bounded
  exact of_within fuel t args hfuel

end HeadExposure

/-- Observable code has a finite head skeleton, uniformly at symbolic arguments. -/
theorem converges_head_bound {t : Code} (ht : Converges t) :
    ∃ n,
      (∀ env : Fin (n + 1) → Behavior,
        (⊤ : Behavior) ≤ Behavior.applyList (Behavior.ofCode t) (List.ofFn env)) ∨
      (∃ (i : Fin (n + 1)) (k : Nat), ∀ env : Fin (n + 1) → Behavior,
        Behavior.applyList (env i) (List.replicate k ⊥) ≤
          Behavior.applyList (Behavior.ofCode t) (List.ofFn env)) := by
  obtain ⟨n, hn⟩ := ht
  have hn' : Succeeds t (List.replicate (n + 1) .top) := by
    simpa only [List.replicate_succ'] using hn.append [.top]
  have hs : Succeeds (HeadExpr.eraseTop (.const t : HeadExpr (Fin (n + 1))))
      ((List.ofFn (fun i : Fin (n + 1) => HeadExpr.var i)).map HeadExpr.eraseTop) := by
    simpa only [List.map_ofFn, Function.comp_def, HeadExpr.eraseTop, List.ofFn_const] using hn'
  obtain ⟨result, hr⟩ := HeadExposure.of_succeeds hs
  refine ⟨n, ?_⟩
  cases result with
  | top =>
    left
    intro env
    simpa only [HeadResult.eval, HeadExpr.evalStack, HeadExpr.eval, List.map_ofFn,
      Function.comp_def] using hr.sound env
  | var i args =>
    right
    refine ⟨i, args.length, fun env => ?_⟩
    have hb := Behavior.applyList_bot_le (env i) (args.map (HeadExpr.eval env))
    rw [List.length_map] at hb
    exact hb.trans (by
      simpa only [HeadResult.eval, HeadExpr.evalStack, HeadExpr.eval, List.map_ofFn,
        Function.comp_def] using hr.sound env)

end Hstar.Observation
