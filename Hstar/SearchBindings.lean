module

public import Hstar.SearchAdditivity
import Hstar.PairAggregate

/-!
# A decidable sufficient criterion for additive binding sites

`BindingType.any` admits every behavior. `BindingType.hom a b` admits
functions preserving binary joins that send values satisfying `a` to values
satisfying `b`. A function's result contract is separate from its own
additivity, so partial application cannot silently inherit additivity.

`BindingExpr` is lambda-join syntax with a domain annotation on each
application. Erasure forgets those annotations and uses the existing
`LambdaKappa` compiler. `check` is a total Boolean certificate checker,
not an inference procedure for unannotated programs. Its soundness holds
under every environment satisfying the declared variable contracts,
including repeated variables and values passed through other functions.
Lambda additivity uses the conservative, environment-independent S1 test.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

inductive BindingType where
  | any
  | hom : BindingType → BindingType → BindingType
  deriving DecidableEq

namespace BindingType

def Holds : BindingType → Behavior → Prop
  | .any, _ => True
  | .hom a b, f => PreservesJoin f ∧ ∀ x, a.Holds x → b.Holds (app f x)

theorem holds_bot (a : BindingType) : a.Holds ⊥ := by
  induction a with
  | any => trivial
  | hom a b _ ih =>
    exact ⟨bot_preservesJoin, fun x _ => by simpa only [bot_apply] using ih⟩

theorem holds_top (a : BindingType) : a.Holds ⊤ := by
  induction a with
  | any => trivial
  | hom a b _ ih =>
    exact ⟨top_preservesJoin, fun x _ => by simpa only [top_apply] using ih⟩

theorem holds_sup (a : BindingType) {f g : Behavior} (hf : a.Holds f) (hg : a.Holds g) :
    a.Holds (f ⊔ g) := by
  induction a generalizing f g with
  | any => trivial
  | hom a b _ ih =>
    refine ⟨?_, ?_⟩
    · intro x y
      rw [sup_app, sup_app, sup_app, hf.1, hg.1]
      exact sup_sup_sup_comm _ _ _ _
    · intro x hx
      rw [sup_app]
      exact ih (hf.2 x hx) (hg.2 x hx)

end BindingType

/-- Additivity of a value alone does not certify its partially applied outputs. -/
theorem additive_binding_needs_result_contract :
    ∃ f x : Behavior, PreservesJoin f ∧ ¬ PreservesJoin (app f x) := by
  refine ⟨Algebra.denote .identity, selfApply, identity_preservesJoin, ?_⟩
  rw [Observation.Behavior.identity_apply]
  exact selfApply_not_preservesJoin

inductive BindingExpr : Nat → Type where
  | var {n : Nat} : Fin n → BindingExpr n
  | raw {n : Nat} : LambdaKappa n → BindingExpr n
  | bot {n : Nat} : BindingExpr n
  | top {n : Nat} : BindingExpr n
  | join {n : Nat} : BindingExpr n → BindingExpr n → BindingExpr n
  | app {n : Nat} : BindingType → BindingExpr n → BindingExpr n → BindingExpr n
  | lam {n : Nat} : BindingExpr (n + 1) → BindingExpr n
  | kon {n : Nat} : BindingExpr n → BindingExpr n

namespace BindingExpr

def erase {n : Nat} : BindingExpr n → LambdaKappa n
  | .var v => .var v
  | .raw t => t
  | .bot => .bot
  | .top => .top
  | .join a b => .join a.erase b.erase
  | .app _ f x => .app f.erase x.erase
  | .lam b => .lam b.erase
  | .kon b => .kon b.erase

def check {n : Nat} (Γ : Fin n → BindingType) (t : BindingExpr n) : BindingType → Bool
  | .any => true
  | .hom a b => match t with
    | .var v => decide (Γ v = .hom a b)
    | .raw _ => false
    | .bot | .top => true
    | .join f g => f.check Γ (.hom a b) && g.check Γ (.hom a b)
    | .app domain f x => f.check Γ (.hom domain (.hom a b)) && x.check Γ domain
    | .lam body => body.erase.additiveIn 0 && body.check (Fin.cases a Γ) b
    | .kon body => body.check Γ b

theorem check_sound {n : Nat} (t : BindingExpr n) (Γ : Fin n → BindingType)
    (a : BindingType) (h : t.check Γ a = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) : a.Holds (t.erase.denote env) := by
  induction t generalizing a with
  | var v =>
    cases a with
    | any => trivial
    | hom a b =>
      have hh : Γ v = .hom a b := of_decide_eq_true h
      exact hh ▸ he v
  | raw =>
    cases a with
    | any => trivial
    | hom a b => cases h
  | bot =>
    simpa only [erase, LambdaKappa.denote, LambdaKappa.toExpr, Algebra.eval, denote_bottom]
      using a.holds_bot
  | top =>
    simpa only [erase, LambdaKappa.denote, LambdaKappa.toExpr, Algebra.eval, denote_top]
      using a.holds_top
  | join f g hf hg =>
    cases a with
    | any => trivial
    | hom a b =>
      obtain ⟨hfa, hga⟩ := Bool.and_eq_true_iff.mp h
      rw [erase, LambdaKappa.denote_join]
      exact BindingType.holds_sup _ (hf Γ _ hfa env he) (hg Γ _ hga env he)
  | app domain f x hf hx =>
    cases a with
    | any => trivial
    | hom a b =>
      obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp h
      exact (hf Γ _ hfa env he).2 _ (hx Γ domain hxa env he)
  | lam body ih =>
    cases a with
    | any => trivial
    | hom a b =>
      obtain ⟨hadd, hbody⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨LambdaKappa.preservesJoin_of_additive (.lam body.erase) hadd env, ?_⟩
      intro x hx
      rw [erase, LambdaKappa.denote_lam_apply]
      apply ih (Fin.cases a Γ) b hbody (Fin.cases x env)
      intro v
      exact Fin.cases hx (fun i => he i) v
  | kon body ih =>
    cases a with
    | any => trivial
    | hom a b =>
      refine ⟨LambdaKappa.preservesJoin_of_additive (.kon body.erase) rfl env, ?_⟩
      intro x _
      rw [erase, LambdaKappa.denote_kon_apply]
      exact ih Γ b h env he

/-- The declared result contract, rather than the function's own
additivity alone, guarantees additivity of a value passed through a call. -/
theorem checked_result_preservesJoin {n : Nat} (t : BindingExpr n)
    (Γ : Fin n → BindingType) (a b : BindingType)
    (h : t.check Γ (.hom a b) = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) : PreservesJoin (t.erase.denote env) :=
  (t.check_sound Γ (.hom a b) h env he).1

theorem checked_variable_argument_sup {n : Nat} (Γ : Fin n → BindingType)
    (env : Fin n → Behavior) (he : ∀ v, (Γ v).Holds (env v))
    (v : Fin n) (a b : BindingType) (hv : Γ v = .hom a b) (x y : Behavior) :
    Observation.Behavior.app (env v) (x ⊔ y) =
      Observation.Behavior.app (env v) x ⊔ Observation.Behavior.app (env v) y := by
  have hh := he v
  rw [hv] at hh
  exact hh.1 x y

/-- A direct binding site, with arbitrary copies in its checked body.
The S1 premise separately certifies additivity of the lambda itself. -/
theorem check_bind {n : Nat} (Γ : Fin n → BindingType) (domain result : BindingType)
    (body : BindingExpr (n + 1)) (rhs : BindingExpr n)
    (hbody : body.check (Fin.cases domain Γ) result = true)
    (hrhs : rhs.check Γ domain = true) (hadd : body.erase.additiveIn 0 = true) :
    (app domain (.lam body) rhs).check Γ result = true := by
  cases result with
  | any => rfl
  | hom a b =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hadd, hbody⟩, hrhs⟩

/-- The two-argument first selector, with a contract at both argument positions. -/
def selectorType : BindingType := .hom .any (.hom .any .any)

/-- A selector passes through identity, is bound, and is copied into both join parts. -/
def copiedSelector : BindingExpr 0 :=
  .app selectorType (.lam (.join (.var 0) (.var 0)))
    (.app selectorType (.lam (.var 0)) (.lam (.lam (.var 1))))

theorem copiedSelector_checked : copiedSelector.check Fin.elim0 selectorType = true := by decide

theorem copiedSelector_contract :
    selectorType.Holds (copiedSelector.erase.denote Fin.elim0) :=
  copiedSelector.check_sound Fin.elim0 selectorType copiedSelector_checked Fin.elim0
    (fun v => Fin.elim0 v)

end BindingExpr
end Hstar
