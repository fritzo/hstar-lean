module

public import Hstar.TestableList
import Hstar.Pair.JoinObstruction

/-!
# Compilation of a total algebraic core to guarded equations

Expressions map an input tuple to a result. Products carry variables and
the structural recursion step receives the input, predecessor, and
recursive result. Compilation emits finite terms in the combinatory
calculus and is exact on encoded arguments.
-/

@[expose] public noncomputable section

namespace Hstar.GuardedExport

open Observation (Behavior)
open Observation.Behavior TestingLogic
open scoped Hstar.ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)

inductive Ty where
  | unit | bool | nat
  | prod (a b : Ty)
  | list (a : Ty)

abbrev Ty.Value : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .prod a b => a.Value × b.Value
  | .list a => List a.Value

def Ty.testable : (a : Ty) → Testable a.Value
  | .unit => Testable.unit
  | .bool => Testable.bool
  | .nat => Testable.nat
  | .prod a b => a.testable.prod b.testable
  | .list a => a.testable.list

abbrev Ty.encode (a : Ty) : a.Value → Behavior := a.testable.encode

def numeralLiteral : Nat → Term
  | 0 => .k
  | n + 1 => .app .inr (numeralLiteral n)

private theorem numeralLiteral_denote (n : Nat) :
    (Algebra.denote (numeralLiteral n) : Behavior) = Testable.numeral n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change app (Algebra.denote .inr) (Algebra.denote (numeralLiteral n)) = _
      rw [ih]
      rfl

/-- Serialize a concrete source value as a closed term. -/
def Ty.literal : (a : Ty) → a.Value → Term
  | .unit, _ => .identity
  | .bool, false => .app .k .identity
  | .bool, true => .k
  | .nat, n => numeralLiteral n
  | .prod a b, (u, v) => .app (.app .pair (a.literal u)) (b.literal v)
  | .list a, xs => xs.foldr (fun x t => .app .inr (.app (.app .pair (a.literal x)) t)) .k

theorem Ty.literal_denote (a : Ty) (x : a.Value) :
    (Algebra.denote (a.literal x) : Behavior) = a.encode x := by
  induction a with
  | unit => rfl
  | bool => cases x <;> rfl
  | nat => exact numeralLiteral_denote x
  | prod a b ha hb =>
      change Algebra.pair (Algebra.denote (a.literal x.1)) (Algebra.denote (b.literal x.2)) =
        Algebra.pair (a.encode x.1) (b.encode x.2)
      rw [ha, hb]
  | list a ha =>
      induction x with
      | nil => rfl
      | cons x xs ih =>
          change inr (Algebra.pair (Algebra.denote (a.literal x))
            (Algebra.denote ((Ty.list a).literal xs))) = inr (Algebra.pair (a.encode x)
              (Testable.encodeList a.testable xs))
          rw [ha, ih]
          rfl

inductive Expr : Ty → Ty → Type where
  | id (a : Ty) : Expr a a
  | comp {a b c : Ty} (f : Expr b c) (g : Expr a b) : Expr a c
  | unit (a : Ty) : Expr a .unit
  | bool (a : Ty) (b : Bool) : Expr a .bool
  | zero (a : Ty) : Expr a .nat
  | succ : Expr .nat .nat
  | first (a b : Ty) : Expr (.prod a b) a
  | second (a b : Ty) : Expr (.prod a b) b
  | pair {a b c : Ty} (u : Expr a b) (v : Expr a c) : Expr a (.prod b c)
  | nil (a c : Ty) : Expr a (.list c)
  | cons {a c : Ty} (head : Expr a c) (tail : Expr a (.list c)) : Expr a (.list c)
  | ite {a b : Ty} (p : Expr a .bool) (u v : Expr a b) : Expr a b
  | recNat {a b : Ty} (z : Expr a b) (s : Expr (.prod a (.prod .nat b)) b)
      (n : Expr a .nat) : Expr a b
  | recList {a b c : Ty} (z : Expr a b) (s : Expr (.prod a (.prod (.prod c (.list c)) b)) b)
      (xs : Expr a (.list c)) : Expr a b

def Expr.eval {a b : Ty} : Expr a b → a.Value → b.Value
  | .id _, x => x
  | .comp f g, x => f.eval (g.eval x)
  | .unit _, _ => ()
  | .bool _ b, _ => b
  | .zero _, _ => Nat.zero
  | .succ, n => Nat.succ n
  | .first _ _, x => x.1
  | .second _ _, x => x.2
  | .pair u v, x => (u.eval x, v.eval x)
  | .nil _ _, _ => []
  | .cons h t, x => h.eval x :: t.eval x
  | .ite p u v, x => Bool.rec (v.eval x) (u.eval x) (p.eval x)
  | .recNat z s n, x => Nat.rec (z.eval x) (fun i r => s.eval (x, i, r)) (n.eval x)
  | .recList z s xs, x => List.rec (z.eval x) (fun h t r => s.eval (x, (h, t), r)) (xs.eval x)

def firstTerm : Term := Hstar.Expr.closeFin
  ((.app (.var 0) (.const .k) : Hstar.Expr (Fin 1)).bindFin)

def secondTerm : Term := Hstar.Expr.closeFin
  ((.app (.var 0) (.const (.app .k .identity)) : Hstar.Expr (Fin 1)).bindFin)

/-- One step of structural recursion. `next` selects the recursive argument
from the constructor payload. The step receives the environment, payload,
and recursive result. -/
@[irreducible] def recStep (next z stepCode : Term) : Term :=
  let step : Hstar.Expr (Fin 4) := .app (.const stepCode) (.app (.app (.const .pair) (.var 2))
    (.app (.app (.const .pair) (.var 0)) (.app (.app (.var 3) (.var 2)) (.app (.const next) (.var 0)))))
  let body : Hstar.Expr (Fin 3) := .app (.app (.var 0) (.app (.const z) (.var 1))) step.bindFin
  Hstar.Expr.closeFin body.bindFin.bindFin.bindFin

@[irreducible] def recTerm (next z stepCode : Term) : Term := .app .leastFixedPoint (recStep next z stepCode)

def Expr.compile {a b : Ty} : Expr a b → Term
  | .id _ => .identity
  | .comp f g => .comp f.compile g.compile
  | .unit _ => .app .k .identity
  | .bool _ false => .app .k (.app .k .identity)
  | .bool _ true => .app .k .k
  | .zero _ => .app .k .k
  | .succ => .inr
  | .first _ _ => firstTerm
  | .second _ _ => secondTerm
  | .pair u v => .app (.app .s (.comp .pair u.compile)) v.compile
  | .nil _ _ => .app .k .k
  | .cons h t => .comp .inr (.app (.app .s (.comp .pair h.compile)) t.compile)
  | .ite p u v => .app (.app .s (.app (.app .s p.compile) u.compile)) v.compile
  | .recNat z s n => .app (.app .s (recTerm .identity z.compile s.compile)) n.compile
  | .recList z s xs => .app (.app .s (recTerm secondTerm z.compile s.compile)) xs.compile

abbrev Expr.meaning {a b : Ty} (e : Expr a b) : Behavior := Algebra.denote e.compile

private theorem denote_firstTerm (x : Behavior) :
    app (Algebra.denote firstTerm) x = app x (Algebra.denote .k) := by
  simp only [firstTerm, Hstar.Expr.denote_closeFin, Hstar.Expr.eval_bindFin_apply, Algebra.eval]
  rfl

private theorem denote_secondTerm (x : Behavior) :
    app (Algebra.denote secondTerm) x = app x falseSelector := by
  simp only [secondTerm, Hstar.Expr.denote_closeFin, Hstar.Expr.eval_bindFin_apply, Algebra.eval]
  rfl

private theorem recStep_apply (next z stepCode : Term) (r x n : Behavior) :
    app (app (app (Algebra.denote (recStep next z stepCode)) r) x) n =
      app (app n (app (Algebra.denote z) x))
        (ClosedLambda.lam1 (ClosedLambda.cst (Algebra.denote stepCode) ⋆
          (ClosedLambda.cst (Algebra.denote .pair) ⋆ ClosedLambda.cst x ⋆
            (ClosedLambda.cst (Algebra.denote .pair) ⋆ v0 ⋆
              (ClosedLambda.cst r ⋆ ClosedLambda.cst x ⋆ (ClosedLambda.cst (Algebra.denote next) ⋆ v0)))))) := by
  simp only [recStep, Hstar.Expr.denote_closeFin, Hstar.Expr.eval_bindFin_apply, Algebra.eval,
    Fin.cases_zero]
  congr 1
  apply ext
  intro p
  simp only [Hstar.Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, ClosedLambda.lam1_apply,
    ClosedLambda.eval_cst]
  rfl

private theorem recTerm_unfold (next z stepCode : Term) :
    (Algebra.denote (recTerm next z stepCode) : Behavior) =
      app (Algebra.denote (recStep next z stepCode)) (Algebra.denote (recTerm next z stepCode)) := by
  let f : Behavior := Algebra.denote (recStep next z stepCode)
  have hf : (Algebra.denote (recTerm next z stepCode) : Behavior) = fixed f := by
    rw [recTerm]
    exact leastFixedPoint_apply f
  rw [hf]
  exact fixed_unfold f

theorem recTerm_nullary (next z stepCode : Term) (x : Behavior) :
    app (app (Algebra.denote (recTerm next z stepCode)) x) (Algebra.denote .k) = app (Algebra.denote z) x := by
  conv_lhs => rw [recTerm_unfold, recStep_apply, k_apply]

theorem recTerm_payload (next z stepCode : Term) (x p : Behavior) :
    app (app (Algebra.denote (recTerm next z stepCode)) x) (inr p) = app (Algebra.denote stepCode)
      (Algebra.pair x (Algebra.pair p (app (app (Algebra.denote (recTerm next z stepCode)) x)
        (app (Algebra.denote next) p)))) := by
  conv_lhs => rw [recTerm_unfold, recStep_apply, inr_apply]
  simp only [ClosedLambda.lam1_apply, Algebra.eval, Fin.cases_zero, ClosedLambda.eval_cst, Algebra.pair]
  rfl

/-- Compiled expressions agree with source evaluation on every total input. -/
theorem Expr.compile_sound {a b : Ty} (e : Expr a b) (x : a.Value) :
    app e.meaning (a.encode x) = b.encode (e.eval x) := by
  induction e with
  | id a => exact Observation.Behavior.identity_apply _
  | comp f g hf hg =>
      change app (Algebra.comp f.meaning g.meaning) _ = _
      rw [Observation.Behavior.comp_apply, hg, hf]
      rfl
  | unit a =>
      change app (app (Algebra.denote .k) I) _ = I
      exact k_apply _ _
  | bool a b =>
      cases b
      · change app (app (Algebra.denote .k) falseSelector) _ = falseSelector
        exact k_apply _ _
      · change app (app (Algebra.denote .k) (Algebra.denote .k)) _ = Algebra.denote .k
        exact k_apply _ _
  | zero a =>
      change app (app (Algebra.denote .k) (Algebra.denote .k)) _ = Algebra.denote .k
      exact k_apply _ _
  | succ => rfl
  | first a b =>
      change app (Algebra.denote firstTerm) (Algebra.pair _ _) = _
      rw [denote_firstTerm, pair_k_apply]
      rfl
  | second a b =>
      change app (Algebra.denote secondTerm) (Algebra.pair _ _) = _
      rw [denote_secondTerm, pair_false_apply]
      rfl
  | pair u v hu hv =>
      change app (tested (Algebra.comp (Algebra.denote .pair) u.meaning) v.meaning) _ = _
      rw [tested_apply, Observation.Behavior.comp_apply, hu, hv]
      rfl
  | nil a c =>
      change app (app (Algebra.denote .k) (Algebra.denote .k)) _ = Algebra.denote .k
      exact k_apply _ _
  | cons h t hh ht =>
      change app (Algebra.comp (Algebra.denote .inr)
        (tested (Algebra.comp (Algebra.denote .pair) h.meaning) t.meaning)) _ = _
      rw [Observation.Behavior.comp_apply, tested_apply, Observation.Behavior.comp_apply, hh, ht]
      rfl
  | ite p u v hp hu hv =>
      change app (tested (tested p.meaning u.meaning) v.meaning) _ = _
      rw [tested_apply, tested_apply, hp, hu, hv]
      cases he : p.eval x
      · change app (app falseSelector _) _ = _
        rw [falseSelector_apply]
        rw [Expr.eval, he]
      · change app (app (Algebra.denote .k) _) _ = _
        rw [k_apply]
        rw [Expr.eval, he]
  | recNat z s n hz hs hn =>
      have hc : (Expr.recNat z s n).meaning =
          tested (Algebra.denote (recTerm .identity z.compile s.compile)) n.meaning := rfl
      rw [hc, tested_apply, hn]
      change app (app (Algebra.denote (recTerm .identity z.compile s.compile)) _)
        (Testable.numeral (n.eval x)) = _
      simp only [Expr.eval]
      generalize n.eval x = k
      induction k with
      | zero => rw [Testable.numeral, recTerm_nullary]; exact hz x
      | succ i ih =>
          rw [Testable.numeral, recTerm_payload, Observation.Behavior.identity_apply, ih]
          exact hs (x, i, _)
  | recList z s xs hz hs hxs =>
      have hc : (Expr.recList z s xs).meaning =
          tested (Algebra.denote (recTerm secondTerm z.compile s.compile)) xs.meaning := rfl
      rw [hc, tested_apply, hxs]
      simp only [Expr.eval]
      generalize xs.eval x = ys
      induction ys with
      | nil =>
          change app (app (Algebra.denote (recTerm secondTerm z.compile s.compile)) _)
            (Algebra.denote .k) = _
          rw [recTerm_nullary]
          exact hz x
      | cons h t ih =>
          change app (app (Algebra.denote (recTerm secondTerm z.compile s.compile)) _)
            (inr (Algebra.pair _ _)) = _
          rw [recTerm_payload, denote_secondTerm, pair_false_apply]
          change app (app (Algebra.denote (recTerm secondTerm z.compile s.compile)) _)
            (Testable.encodeList _ t) = _ at ih
          rw [ih]
          exact hs (x, (h, t), _)

theorem Expr.preserves_total {a b : Ty} (e : Expr a b) {x : Behavior}
    (h : a.testable.Total x) : b.testable.Total (app e.meaning x) := by
  obtain ⟨v, rfl⟩ := (a.testable.total_iff _).mp h
  rw [e.compile_sound]
  exact b.testable.total_encode _

/-- The closed instance of a compiled expression at a concrete value. -/
def Expr.instantiate {a b : Ty} (e : Expr a b) (x : a.Value) : Term := .app e.compile (a.literal x)

theorem Expr.instantiate_sound {a b : Ty} (e : Expr a b) (x : a.Value) :
    (Algebra.denote (e.instantiate x) : Behavior) = Algebra.denote (b.literal (e.eval x)) := by
  change app e.meaning (Algebra.denote (a.literal x)) = _
  rw [a.literal_denote, e.compile_sound, b.literal_denote]

/-- The compiled function as an inhabitant of the arrow closure. -/
def Expr.typedMeaning {a b : Ty} (e : Expr a b) : Behavior :=
  app (TypeConstruction.arrow a.testable.cast b.testable.cast) e.meaning

theorem Expr.typedMeaning_sound {a b : Ty} (e : Expr a b) (x : a.Value) :
    app e.typedMeaning (a.encode x) = b.encode (e.eval x) := by
  rw [Expr.typedMeaning, TypeConstruction.arrow_apply, (a.testable.total_encode x).1,
    e.compile_sound, (b.testable.total_encode (e.eval x)).1]

/-- Requiring both the raw and cast inputs to pass gives a strict guard on
raw arguments and certifies the cast argument as a total value. -/
def Ty.guard (a : Ty) : Behavior := testAnd a.testable.test a.testable.testOn

theorem Ty.isTest_guard (a : Ty) : IsTest a.guard :=
  a.testable.isTest.and a.testable.isTest_testOn

theorem Ty.total_cast_of_pass {a : Ty} {x : Behavior} (h : Passes a.guard x) :
    a.testable.Total (app a.testable.cast x) := by
  have hh := ((testAnd_pass_iff a.testable.isTest a.testable.isTest_testOn).mp h).2
  exact ⟨a.testable.isClosure.idempotent x, (a.testable.testOn_apply x).symm.trans hh⟩

theorem Ty.pass_guard_encode (a : Ty) (v : a.Value) : Passes a.guard (a.encode v) := by
  obtain ⟨hc, ht⟩ := a.testable.total_encode v
  apply (testAnd_pass_iff a.testable.isTest a.testable.isTest_testOn).mpr
  refine ⟨ht, ?_⟩
  unfold Passes
  rwa [Testable.testOn_apply, hc]

/-- Cast the argument before running the compiled term. -/
def Expr.castInput {a b : Ty} (e : Expr a b) : Behavior := Algebra.comp e.meaning a.testable.cast

/-- A source equation becomes a literal equality of tested abstractions. -/
theorem guarded_compile_eq {a b : Ty} {e f : Expr a b} (h : ∀ x, e.eval x = f.eval x) :
    GuardedEq a.guard e.castInput f.castInput := by
  apply (guardedEq_iff (a.isTest_guard)).mpr
  intro x hx
  obtain ⟨v, hv⟩ := (a.testable.total_iff _).mp (a.total_cast_of_pass hx)
  simp only [Expr.castInput, Observation.Behavior.comp_apply, hv, Expr.compile_sound, h v]

/-- Turn a total Boolean premise into a guard. The Boolean uses the true
and false selectors, so selecting between the identity and bottom records
exactly its truth on total inputs. -/
def Expr.premise {a : Ty} (p : Expr a .bool) : Behavior :=
  testAnd a.guard (app testType (tested (tested p.castInput (constant I)) (constant ⊥)))

theorem Expr.isTest_premise {a : Ty} (p : Expr a .bool) : IsTest p.premise :=
  a.isTest_guard.and (isTest_testType_apply _)

/-- On the guarded domain the compiled premise returns a two-valued
verdict for the source Boolean. -/
theorem Expr.premise_apply_of_pass {a : Ty} (p : Expr a .bool) {x : Behavior} {v : a.Value}
    (h : Passes a.guard x) (hv : app a.testable.cast x = a.encode v) :
    app p.premise x = if p.eval v then I else ⊥ := by
  let b := app testType (tested (tested p.castInput (constant I)) (constant ⊥))
  have hp : app p.castInput x = Ty.bool.encode (p.eval v) := by
    rw [Expr.castInput, Observation.Behavior.comp_apply, hv, Expr.compile_sound]
  have htest : app b x = if p.eval v then I else ⊥ := by
    dsimp only [b]
    rw [testType_apply, tested_apply, tested_apply, hp, constant_apply, constant_apply]
    cases hpv : p.eval v
    · change app rawSemi (app (app falseSelector I) ⊥) = ⊥
      rw [falseSelector_apply]
      exact (rawSemi_fixed_iff _).mpr (Or.inl rfl)
    · change app rawSemi (app (app (Algebra.denote .k) I) ⊥) = I
      rw [k_apply]
      exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))
  change app (testAnd a.guard b) x = _
  rw [testAnd_apply, show app a.guard x = I from h, htest, Behavior.identity_apply]
  cases p.eval v <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, bot_apply, Behavior.identity_apply, sup_idem]

/-- A compiled Boolean premise passes exactly on guarded inputs where its
decoded source Boolean is true. -/
theorem Expr.passes_premise_iff {a : Ty} (p : Expr a .bool) {x : Behavior} :
    Passes p.premise x ↔ Passes a.guard x ∧
      ∃ v, app a.testable.cast x = a.encode v ∧ p.eval v = true := by
  constructor
  · intro hp
    have hx := ((testAnd_pass_iff a.isTest_guard (isTest_testType_apply _)).mp hp).1
    obtain ⟨v, hv⟩ := (a.testable.total_iff _).mp (a.total_cast_of_pass hx)
    refine ⟨hx, v, hv, ?_⟩
    unfold Passes at hp
    rw [p.premise_apply_of_pass hx hv] at hp
    cases he : p.eval v
    · rw [he] at hp
      exact (identity_ne_bot hp.symm).elim
    · rfl
  · rintro ⟨hx, v, hv, hp⟩
    unfold Passes
    rw [p.premise_apply_of_pass hx hv, hp, ite_eq_left rfl]

/-- Proved conditional equations compile to guarded equality. Any source
premises represented by a total Boolean expression are erased to a test. -/
theorem guarded_compile_implication {a b : Ty} {p : Expr a .bool} {e f : Expr a b}
    (h : ∀ x, p.eval x = true → e.eval x = f.eval x) :
    GuardedEq p.premise e.castInput f.castInput := by
  apply (guardedEq_iff p.isTest_premise).mpr
  intro x hx
  obtain ⟨_, v, hv, hpTrue⟩ := p.passes_premise_iff.mp hx
  simp only [Expr.castInput, Observation.Behavior.comp_apply, hv, Expr.compile_sound, h v hpTrue]

end Hstar.GuardedExport
