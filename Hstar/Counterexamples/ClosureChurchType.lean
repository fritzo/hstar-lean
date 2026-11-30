module

public import Hstar.DependentTypeClosure
public import Hstar.Church.NumeralCast
import Hstar.BasicTypes

/-!
# A nontrivial nonnumeral inhabitant of the closure-based Church type

V is the least-closure operator. The type is ∀a:V. (a → a) → a → a,
with explicit type passing and hereditary closure arrows. Its cast of
λa. (zero ⊔ one) is a finite definable fixed point, distinct from bottom,
top, and every ordinary type-passed Church numeral. At the identity type
argument it computes the choice of zero and one. This proves failure of
literal numeral-only data correctness. The nondeterministic A cast also
allows joins of numerals; no separation from that interpretation is claimed.
-/

@[expose] public section

namespace Hstar.Term

def closureChurchFamily : Term := Expr.closeFin
  ((let e : Expr (Fin 1) := .app (.app (.const .typeArrow) (.var 0)) (.var 0)
    (.app (.app (.const .typeArrow) e) e : Expr (Fin 1))).bindFin)

def closureChurchType : Term := .app (.app .dependentArrow .closure) .closureChurchFamily

def closureChurchChoice : Term := .app .closureChurchType (.app .k
  (ChurchNumeral.Tree.join (ChurchNumeral.numeral 0) (ChurchNumeral.numeral 1)).compile)

end Hstar.Term

namespace Hstar.TypeConstruction.ClosureChurch

open Observation (Behavior)
open Observation.Behavior

def family : Behavior := Algebra.denote .closureChurchFamily
def type : Behavior := Algebra.denote .closureChurchType
def choice : Behavior := Algebra.denote .closureChurchChoice

theorem family_apply (a : Behavior) :
    app family a = arrow (arrow a a) (arrow a a) := by
  simp only [family, Term.closureChurchFamily, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem type_def : type = dependentArrow (Algebra.denote .closure) family := rfl

theorem type_isClosure : IsClosure type := by
  rw [type_def]
  apply isClosure_forall_closures
  intro a ha
  rw [family_apply]
  exact (ha.arrow ha).arrow (ha.arrow ha)

private theorem arrow_identity_identity :
    arrow (Algebra.denote .identity) (Algebra.denote .identity) = Algebra.denote .identity := by
  apply ext
  intro f
  apply ext
  intro x
  rw [arrow_apply, Observation.Behavior.identity_apply, Observation.Behavior.identity_apply, Observation.Behavior.identity_apply]

/-- At the identity closure the type-passing cast leaves the term's
computation unchanged. -/
theorem type_at_identity (f : Behavior) :
    app (app type f) (Algebra.denote .identity) = app f (Algebra.denote .identity) := by
  rw [type_def, dependentArrow_apply]
  change app (app family (closure (Algebra.denote .identity)))
    (app f (closure (Algebra.denote .identity))) = _
  rw [closure_identity, family_apply, arrow_identity_identity, arrow_identity_identity,
    Observation.Behavior.identity_apply]

private theorem compiledTree_apply (t : ChurchNumeral.Tree) (h x : Behavior) :
    app (app (Algebra.denote t.compile) h) x =
      t.body.denote (Fin.cases x (Fin.cases h Fin.elim0)) := by
  rw [ChurchNumeral.Tree.compile, LambdaKappa.denote_compile, ChurchNumeral.Tree.term_apply]

theorem choice_fixed : app type choice = choice :=
  type_isClosure.idempotent (app (Algebra.denote .k)
    (Algebra.denote (ChurchNumeral.Tree.join (ChurchNumeral.numeral 0)
      (ChurchNumeral.numeral 1)).compile))

theorem choice_apply (h x : Behavior) :
    app (app (app choice (Algebra.denote .identity)) h) x = x ⊔ app h x := by
  change app (app (app (app type (app (Algebra.denote .k)
    (Algebra.denote (ChurchNumeral.Tree.join (ChurchNumeral.numeral 0)
      (ChurchNumeral.numeral 1)).compile))) (Algebra.denote .identity)) h) x = _
  rw [type_at_identity, k_apply, compiledTree_apply]
  rfl

theorem choice_ne_bot : choice ≠ ⊥ := by
  intro h
  have he := choice_apply ⊤ ⊥
  rw [h, bot_apply, bot_apply, bot_apply, top_apply, bot_sup_eq] at he
  exact Observation.Behavior.bot_ne_top he

theorem choice_ne_top : choice ≠ ⊤ := by
  intro h
  have he := choice_apply (Algebra.denote .identity) ⊥
  rw [h, top_apply, top_apply, top_apply, Observation.Behavior.identity_apply, sup_idem] at he
  exact _root_.top_ne_bot he

private theorem numeral_body_bot_succ (n : Nat) (x : Behavior) :
    (ChurchNumeral.numeral (n + 1)).body.denote
      (Fin.cases x (Fin.cases ⊥ Fin.elim0)) = ⊥ := bot_apply _

/-- Ordinary type passing adds an ignored type argument to a numeral. -/
def passedNumeral (n : Nat) : Behavior :=
  app (Algebra.denote .k) (Algebra.denote (ChurchNumeral.numeral n).compile)

theorem choice_ne_passedNumeral (n : Nat) : choice ≠ passedNumeral n := by
  intro h
  cases n with
  | zero =>
    have he := choice_apply ⊤ ⊥
    rw [h, passedNumeral, k_apply, compiledTree_apply, top_apply, bot_sup_eq] at he
    change (⊥ : Behavior) = ⊤ at he
    exact Observation.Behavior.bot_ne_top he
  | succ n =>
    have he := choice_apply ⊥ ⊤
    rw [h, passedNumeral, k_apply, compiledTree_apply, numeral_body_bot_succ,
      bot_apply, sup_bot_eq] at he
    exact Observation.Behavior.bot_ne_top he

/-- The finite term witnesses a proper, nonerror, nonbottom inhabitant
outside the ordinary type-passed Church numeral family. -/
theorem nonnumeral_inhabitant :
    app type (Algebra.denote .closureChurchChoice) = Algebra.denote .closureChurchChoice ∧
      (Algebra.denote .closureChurchChoice : Behavior) ≠ ⊥ ∧
      (Algebra.denote .closureChurchChoice : Behavior) ≠ ⊤ ∧
      ∀ n, (Algebra.denote .closureChurchChoice : Behavior) ≠ passedNumeral n :=
  ⟨choice_fixed, choice_ne_bot, choice_ne_top, choice_ne_passedNumeral⟩

end Hstar.TypeConstruction.ClosureChurch
