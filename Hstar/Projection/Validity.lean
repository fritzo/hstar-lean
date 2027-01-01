module

public import Hstar.Pomagma.CompletedWorkZ2Ext
import Hstar.Pomagma.CompletedTypes
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder

/-! # Literal projection into the annihilator calculus

Validity uses the existing formula interpretation. Every bridge below
quantifies over arbitrary completed programs, including noncomputable ones.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work Flat
open Shallow.Basis (concrete)
open DataTerms (value)
local infixl:70 " •ₐ " => app
local notation "V" => value Term.closure
local notation "A" => value Term.typeArrow
local notation "K" => value Term.k

/-- Only the domain cast needs to be idempotent. -/
theorem arrow_eq_iff {a : Completion} (ha : V •ₐ a = a) (b f g : Completion) :
    A •ₐ a •ₐ b •ₐ f = A •ₐ a •ₐ b •ₐ g ↔
      ∀ x, a •ₐ x = x → b •ₐ (f •ₐ x) = b •ₐ (g •ₐ x) := by
  have step (p x : Completion) :
      A •ₐ a •ₐ b •ₐ p •ₐ x = b •ₐ (p •ₐ (a •ₐ x)) :=
    Pomagma.Completed.arrow_apply ..
  constructor
  · intro h x hx
    simpa only [step,hx] using congrArg (app · x) h
  intro h
  apply ext_app
  intro x
  rw [step,step]
  exact h _ (idempotent ha x)

/-- The literal interpretation is the one used by the callable-set theory. -/
def Valid (p : Completion) := Form p ∧ ∀ e, Flat.Holds p e

theorem validity (t : Term) : (truth t).True ↔ Valid (value t) := Iff.rfl

/-- Adding the two short tags preserves truth on the original formula domain. -/
theorem compatible {p : Completion} (hp : Form p) :
    Valid p ↔ Pomagma.CompletedWorkZ2Ext.Z2VALID p := by
  exact ⟨Pomagma.CompletedWorkZ2Ext.flat_valid_to_ext,fun h =>
    ⟨hp,fun e => (Pomagma.CompletedWorkZ2Ext.flat_holds_iff_ext hp).mpr (h.2 e)⟩⟩

theorem equal_iff (x y : Completion) : Valid (concrete.atom x y) ↔ x = y := by
  refine ⟨fun h => ext_app fun e => (holds_atom x y e).mp (h.2 e),?_⟩
  rintro rfl
  exact ⟨Form.atom _ _,fun e => (holds_atom _ _ e).mpr rfl⟩

theorem order_iff (x y : Completion) : Valid (concrete.atom (x ⊔ y) y) ↔ x ≤ y :=
  (equal_iff ..).trans sup_eq_right

theorem failure_iff (x y : Completion) :
    Valid (Semantic.neg (concrete.atom (K •ₐ x ⊔ K •ₐ y) (K •ₐ y))) ↔ ¬ x ≤ y := by
  have atEnv (e : Completion) :
      Flat.Holds (Semantic.neg (concrete.atom (K •ₐ x ⊔ K •ₐ y) (K •ₐ y))) e ↔ ¬ x ≤ y := by
    rw [holds_neg (Form.atom _ _),holds_atom,sup_app]
    simp only [value,k_apply,sup_eq_right]
  exact ⟨fun h => (atEnv x).mp (h.2 x),fun h =>
    ⟨(Form.atom _ _).neg,fun e => (atEnv e).mpr h⟩⟩

def bridges : Bundle :=
  both (fun x y => truth (Spell.atom x y)) Claim.eq ++
  both (fun x y => truth (order x y)) Claim.le ++
  both (fun x y => truth (Spell.neg (order (.app .k x) (.app .k y)))) Claim.nle

theorem bridges_sound : Certified bridges :=
  ((certify_both (fun x y => valid_atom x y)).append
    (certify_both (fun x y => valid_order x y))).append
    (certify_both (fun x y => constant_failure x y))

theorem false_invalid : ¬ Valid (value Work.absurd) := by
  intro h
  have k := (valid_atom _ _).mp ((validity _).mpr h)
  have e := congrArg (app · K) k
  rw [constant_at,constant_at,DataTerms.value_bot] at e
  apply Behavior.bot_ne_top
  apply embedding.injective
  exact e.trans (congrArg embed Behavior.denote_top)

theorem false_underivable {s : Bundle} (ok : Certified s) :
    ¬ Proves s (truth Work.absurd) :=
  fun p => false_invalid ((validity _).mp (p.sound ok))

end Hstar.Observation.Completion.Projection
