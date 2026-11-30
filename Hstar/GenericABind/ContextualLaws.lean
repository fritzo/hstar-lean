module

import Hstar.GenericABind.Soundness
public import Hstar.A.Leastness
import Hstar.PaperExamples
public import Hstar.GenericABind.Adequacy
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.FullAdequacy
public import Hstar.BasicTypes
public import Hstar.GenericABind.FreshSection
import Hstar.GenericABind.AssignedLaws

/-! Contextual consequences of dynamic dominance for the extended
syntax, including the finite SKJ representative of the generic binder. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

theorem closed_context_lemma {x y : Expr 0} (hy : y.nameBound = 0) :
    ClosedApplicativeLess x y ↔ Less x y :=
  ⟨closed_context_lemma_of_assigned_dominance assigned_dominance hy,
    fun h args _ => h.applicative args⟩

theorem code_order_iff {m n : Code} : Less (n := 0) (.code m) (.code n) ↔ Observation.Less m n :=
  ⟨code_order_reflects, code_order_preserves_of_assigned_dominance assigned_dominance⟩

theorem forwarding_context_iff {t : Expr 1} {a : Nat} (ha : t.nameBound ≤ a) :
    Less t (.var 0) ↔ ¬ ∃ last, BadForward (a + 1) (t.beta (.atom (.rigid a))) a last :=
  forwarding_context_iff_of_assigned_dominance assigned_dominance ha

theorem semiTest_eq_rawSemi (t : Expr 1) :
    let u := ((Expr.code (.ofTerm .rawSemi)).app t.lam).app (.code (.ofTerm .bottom))
    Less (semiTest t) u ∧ Less u (semiTest t) :=
  semiTest_eq_rawSemi_of_assigned_dominance assigned_dominance t

theorem contextual_discharge_both {n : Nat} (t : Expr n) :
    let body := t.rename (fun i => i.succ.succ)
    Less body.bind t ∧ Less t body.bind :=
  contextual_discharge_both_of_assigned_dominance assigned_dominance t

theorem contextual_discharge_retraction {n : Nat} (t : Expr (n + 1)) :
    let body := t.rename (Expr.liftRen Fin.succ)
    let result := t.subst (Fin.cases (.code .top) Expr.var)
    Less body.bind result ∧ Less result body.bind :=
  contextual_discharge_retraction_of_assigned_dominance assigned_dominance t

theorem contextual_discharge_section {n : Nat} (t : Expr (n + 1)) :
    let body := t.rename Fin.succ
    let result := t.subst (Fin.cases (.code (.ofTerm .div)) Expr.var)
    Less body.bind result ∧ Less result body.bind :=
  contextual_discharge_section_of_assigned_dominance assigned_dominance t

theorem contextual_cancellation {n : Nat} (a : Nat) (x : Expr n) :
    let t := Expr.app (.atom (.retract a)) (.app (.atom (.sec a)) x)
    Less t x ∧ Less x t := by
  dsimp only
  have he (atoms : Atom → Behavior)
      (exactPairs : ∀ a, Algebra.comp (atoms (.retract a)) (atoms (.sec a)) = Algebra.denote .identity)
      (env : Fin n → Behavior) :
      (Expr.app (.atom (.retract a)) (.app (.atom (.sec a)) x)).denote atoms env = x.denote atoms env := by
    simp only [Expr.denote_app, Expr.denote_atom, ← Behavior.comp_apply, exactPairs a, Behavior.identity_apply]
  exact ⟨less_of_exact_assignment assigned_dominance (fun atoms h env => (he atoms h env).le),
    less_of_exact_assignment assigned_dominance (fun atoms h env => (he atoms h env).ge)⟩

theorem contextual_retraction_lower_bound {n : Nat} {a : Nat} {m x : Expr n}
    (h : Less m (.app (.atom (.sec a)) x)) : Less (.app (.atom (.retract a)) m) x :=
  ((Less.refl _).app h).trans (contextual_cancellation a x).1

theorem contextual_retraction_bottom {n : Nat} (a : Nat) :
    let bot : Expr n := .code (.ofTerm .bottom)
    let t := Expr.app (.atom (.retract a)) bot
    Less t bot ∧ Less bot t := by
  dsimp only
  have he (atoms : Atom → Behavior)
      (exactPairs : ∀ a, Algebra.comp (atoms (.retract a)) (atoms (.sec a)) = Algebra.denote .identity)
      (env : Fin n → Behavior) :
      (Expr.app (.atom (.retract a)) (.code (.ofTerm .bottom))).denote atoms env =
        (Expr.code (.ofTerm .bottom)).denote atoms env := by
    rw [Expr.denote_app, Expr.denote_atom, Expr.denote_code, ← Behavior.denote_eq, denote_bottom]
    exact admissible_strict (exactPairs a).le
  exact ⟨less_of_exact_assignment assigned_dominance (fun atoms h env => (he atoms h env).le),
    less_of_exact_assignment assigned_dominance (fun atoms h env => (he atoms h env).ge)⟩

theorem genericA_contextual_eq :
    Less genericA (.code (.ofTerm .aConstructor)) ∧
      Less (.code (.ofTerm .aConstructor)) genericA := by
  have he (atoms : Atom → Behavior) (env : Fin 0 → Behavior) :
      genericA.denote atoms env = (Expr.code (.ofTerm .aConstructor)).denote atoms env := by
    have hv : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst env
    rw [Expr.denote_code, ← Behavior.denote_eq]
    exact denote_genericA atoms
  exact ⟨SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).le),
    SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).ge)⟩

theorem genericA_representative_spec {c : Code} :
    (Less genericA (.code c) ∧ Less (.code c) genericA) ↔ ASpec (ofCode c) := by
  have he : ofCode c = aConstructor ↔ ASpec (ofCode c) :=
    (a_tfae (ofCode c)).out 2 3
  rw [← he]
  constructor
  · rintro ⟨h, h'⟩
    have hl := code_order_reflects (h'.trans genericA_contextual_eq.1)
    have hr := code_order_reflects (genericA_contextual_eq.2.trans h)
    rw [show aConstructor = ofCode (.ofTerm .aConstructor) from Behavior.denote_eq _]
    exact (show ofCode c ≤ ofCode (.ofTerm .aConstructor) from hl).antisymm hr
  · intro hc
    have heq : ofCode c = ofCode (.ofTerm .aConstructor) := hc.trans (Behavior.denote_eq _)
    exact ⟨genericA_contextual_eq.1.trans (code_order_iff.mpr heq.ge),
      (code_order_iff.mpr heq.le).trans genericA_contextual_eq.2⟩

theorem genericA_horn_callback (f : Expr 0) :
    Less (genericA.app f) ((f.app (.code (.ofTerm .div))).app (.code .top)) := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  simp only [Expr.denote_app, Expr.denote_code, show genericA.denote atoms Fin.elim0 = aConstructor from
    denote_genericA atoms, ← Behavior.denote_eq]
  exact aConstructor_callback_bound _

theorem genericA_horn_composition :
    let t := genericA.app (.code (.ofTerm .b))
    let i : Expr 0 := .code (.ofTerm .identity)
    Less t i ∧ Less i t := by
  have he (atoms : Atom → Behavior) (env : Fin 0 → Behavior) :
      (genericA.app (.code (.ofTerm .b))).denote atoms env =
        (Expr.code (.ofTerm .identity)).denote atoms env := by
    have hv : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst env
    simp only [Expr.denote_app, Expr.denote_code, show genericA.denote atoms Fin.elim0 = aConstructor from
    denote_genericA atoms, ← Behavior.denote_eq]
    exact aBind_comp
  exact ⟨SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).le),
    SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).ge)⟩

theorem genericA_horn_argument (g f : Expr 0) :
    let b : Expr 0 := .code (.ofTerm .b)
    Less (genericA.app ((b.app (b.app g)).app f)) (g.app (genericA.app f)) := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  simp only [Expr.denote_app, Expr.denote_code, show genericA.denote atoms Fin.elim0 = aConstructor from
    denote_genericA atoms, ← Behavior.denote_eq]
  exact aSpec_aConstructor.2.1 _ _

theorem genericA_horn_admissible (r sec : Code) (h : Algebra.Admissible (ofCode r) (ofCode sec)) :
    Less (((Expr.code (.ofTerm .pair)).app (.code r)).app (.code sec)) genericA := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  simp only [Expr.denote_app, Expr.denote_code, show genericA.denote atoms Fin.elim0 = aConstructor from
    denote_genericA atoms, ← Behavior.denote_eq]
  exact aSpec_aConstructor.2.2 _ _ h

end Hstar.GenericABind
