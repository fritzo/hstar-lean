module

public import Hstar.GeneratedPairs
public import Hstar.HeadCheckArity

/-!
# An independent finite SEMI candidate

Aggregate conjugation over the sound generated family, then apply the
corrected closure V. This construction does not presume A's completeness.
It fixes BOT, I, and TOP and includes every verified arity/bubbling check.
The assertion that it has no other fixed points remains open.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- λf r s. r ∘ f ∘ s. -/
def pairConjugation : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app (.const .b) (.var (some none)))
    (.app (.app (.const .b) (.var (some (some none)))) (.var none))))))

def semiStep : Term := .comp .generatedPairs .pairConjugation
def semiCandidate : Term := .app .closure .semiStep

end Term

namespace Observation.Behavior

open scoped Algebra

def semiStep : Behavior := Algebra.comp generatedPairs (Algebra.denote .pairConjugation)
def semiCandidate : Behavior := closure semiStep

theorem pairConjugation_apply (f r t : Behavior) :
    app (app (app (Algebra.denote .pairConjugation) f) r) t =
      Algebra.comp r (Algebra.comp f t) := by
  change (Algebra.denote .pairConjugation : Behavior) ⬝ f ⬝ r ⬝ t = _
  simp only [Term.pairConjugation, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem semiStep_apply (f : Behavior) :
    app semiStep f = app generatedPairs (app (Algebra.denote .pairConjugation) f) :=
  comp_apply _ _ _

theorem semiStep_le_iff (f z : Behavior) :
    app semiStep f ≤ z ↔ ∀ p, GeneratedPair p → Algebra.comp p.1 (Algebra.comp f p.2) ≤ z := by
  rw [semiStep_apply, generatedPairs_apply_le_iff_generated]
  simp only [pairConjugation_apply]

/-- Admissibility alone forces a retraction to preserve BOT. -/
theorem admissible_strict {r t : Behavior} (h : Algebra.Admissible r t) : app r ⊥ = ⊥ := by
  have hbot := (Algebra.admissible_iff r t).mp h ⊥
  exact ((app_mono le_rfl (_root_.bot_le : (⊥ : Behavior) ≤ app t ⊥)).trans hbot).antisymm
    _root_.bot_le

theorem semiStep_bot : app semiStep ⊥ = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply (semiStep_le_iff ⊥ ⊥).mpr
  intro p hp
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp p.1 (Algebra.comp ⊥ p.2)) x ≤ app ⊥ x
  rw [comp_apply, comp_apply, bot_apply, bot_apply, admissible_strict hp.admissible]

theorem semiStep_identity_le : app semiStep (Algebra.denote .identity) ≤ Algebra.denote .identity := by
  apply (semiStep_le_iff _ _).mpr
  intro p hp
  rw [Algebra.identity_comp]
  exact hp.admissible

theorem semiCandidate_bot : app semiCandidate ⊥ = ⊥ :=
  (closure_eq_iff _ _).mpr semiStep_bot.le

theorem semiCandidate_identity :
    app semiCandidate (Algebra.denote .identity) = Algebra.denote .identity :=
  (closure_eq_iff _ _).mpr semiStep_identity_le

theorem semiCandidate_top : app semiCandidate ⊤ = ⊤ :=
  (le_closure semiStep ⊤).antisymm' _root_.le_top

theorem semiCandidate_extensive (f : Behavior) : f ≤ app semiCandidate f := le_closure _ _

theorem semiCandidate_idempotent (f : Behavior) :
    app semiCandidate (app semiCandidate f) = app semiCandidate f := closure_idempotent _ _

theorem GeneratedPair.conjugation_le {p : PairData} (hp : GeneratedPair p) (f : Behavior) :
    Algebra.comp p.1 (Algebra.comp f p.2) ≤ app semiStep f :=
  (semiStep_le_iff f _).mp le_rfl p hp

theorem lower_raise_generated : GeneratedPair (lower, raise) := by
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem push_pull_generated : GeneratedPair (push, pull) := by
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem raiseAction_le_semiStep (f : Behavior) : app raiseAction f ≤ app semiStep f :=
  (raiseAction_apply f).le.trans (lower_raise_generated.conjugation_le f)

theorem pullAction_le_semiStep (f : Behavior) : app pullAction f ≤ app semiStep f :=
  (pullAction_apply f).le.trans (push_pull_generated.conjugation_le f)

theorem headCheck_le_semiCandidate : headCheck ≤ semiCandidate := by
  apply Algebra.le_of_app_le
  intro f
  apply closure_le headStep (semiCandidate_extensive f)
  change app (raiseAction ⊔ pullAction) (app semiCandidate f) ≤ app semiCandidate f
  rw [sup_app]
  apply sup_le
  · exact (raiseAction_le_semiStep _).trans (map_closure_le semiStep f)
  · exact (pullAction_le_semiStep _).trans (map_closure_le semiStep f)

theorem semiCandidate_raise_power (n : Nat) : app semiCandidate (power raise (n + 1)) = ⊤ := by
  have h := app_mono headCheck_le_semiCandidate (le_refl (power raise (n + 1)))
  rw [headCheck_raise_power] at h
  exact h.antisymm' _root_.le_top

theorem semiCandidate_push_power (n : Nat) : app semiCandidate (power push (n + 1)) = ⊤ := by
  have h := app_mono headCheck_le_semiCandidate (le_refl (power push (n + 1)))
  rw [headCheck_push_power] at h
  exact h.antisymm' _root_.le_top

theorem semiCandidate_bubble (n : Nat) : app semiCandidate (bubble n) = ⊤ := by
  have h := app_mono headCheck_le_semiCandidate (le_refl (bubble n))
  rw [headCheck_bubble] at h
  exact h.antisymm' _root_.le_top

theorem denote_semiStep : (Algebra.denote .semiStep : Behavior) = semiStep := by
  change Algebra.comp (Algebra.denote .generatedPairs) (Algebra.denote .pairConjugation) = _
  rw [denote_generatedPairs]
  rfl

theorem denote_semiCandidate : (Algebra.denote .semiCandidate : Behavior) = semiCandidate := by
  change app (Algebra.denote .closure) (Algebra.denote .semiStep) = _
  rw [denote_semiStep]
  rfl

end Observation.Behavior
end Hstar
