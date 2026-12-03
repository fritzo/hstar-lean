module

import Hstar.AdjointPairs
public import Hstar.A.Applications
public import Hstar.AlgebraicCasts
import Hstar.Counterexamples.ALeastnessEnlargement

/-!
# Independence of the fixed-point specification of A

`Behavior.ASpecFix` characterizes A by three clauses without hypotheses:

```text
a B ⊑ I                         (Comp)
a (λr s. g (f r s)) ⊑ g (a f)     (Nat, ProodNatural)
F a ⊑ a                          (Fix)
```

where `F a = ⟨I, I⟩ ⊔ a (widen a)` and `A = Y F`. Each clause is
independent of the other two.

- Bottom satisfies Comp and Nat and fails Fix.
- `⟨DIV, TOP⟩` satisfies Nat and Fix and fails Comp. Its widened
  retraction stays strict.
- `A ⊔ q` with `q f = f ⊥ ⊥ z` and `z x = x TOP` satisfies Comp and Fix
  and fails Nat. Every widened retraction of `A ⊔ q` only adds a term whose
  composite with the widened section is bottom, so the widened pairs stay
  admissible. The callback `λr s. F (⊥ r s)`, with `F = K I`, separates
  `q` from naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior.AFixIndependence

open ASimpleIdentity (operator operator_apply)
open ASimple (sectionStep sectionStep_apply retractStepTerm retractStep_apply checkTerm
  check_apply widenTerm widen_apply kk ii pair_kk_app)
open AConstructor (app_eq_bot_of_embed_le_A)

local notation "TOP" => (Top.top : Behavior)

/-! ### Fix fails: bottom -/

theorem operator_bot_not_le : ¬ app operator ⊥ ≤ ⊥ := by
  intro h
  have ht := app_mono h (le_refl TOP)
  rw [operator_apply, bot_apply, sup_bot_eq, pair_apply, top_apply, top_apply, bot_apply] at ht
  exact (not_le_of_gt bot_lt_top) ht

/-- Bottom satisfies Comp and Nat and fails Fix. -/
theorem fix_clause_independent :
    ∃ a : Behavior, app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
      ProodNatural a ∧ ¬ app operator a ≤ a :=
  ⟨⊥, (bot_apply _).le.trans _root_.bot_le, ProodNatural.bot, operator_bot_not_le⟩

/-! ### Comp fails: the pair of DIV and TOP -/

private theorem pair_le_pair {r s r' s' : Behavior} (hr : r ≤ r') (hs : s ≤ s') :
    Algebra.pair r s ≤ Algebra.pair r' s' := by
  apply le_of_app_le
  intro f
  rw [pair_apply, pair_apply]
  exact app_mono (app_mono le_rfl hr) hs

theorem operator_divTop_le : app operator (Algebra.pair div TOP) ≤ Algebra.pair div TOP := by
  rw [operator_apply, pair_apply, widen_apply]
  apply sup_le
  · refine pair_le_pair ((le_div_iff_strict _).mpr ?_) _root_.le_top
    exact Observation.Behavior.identity_apply _
  · refine pair_le_pair ((le_div_iff_strict _).mpr ?_) _root_.le_top
    rw [retractStep_apply, bot_apply, div_bot, bot_apply, bot_sup_eq, pair_apply, check_apply,
      bot_apply, div_bot, bot_apply]

/-- `⟨DIV, TOP⟩` satisfies Nat and Fix and fails Comp. -/
theorem fix_comp_independent :
    ∃ a : Behavior, ProodNatural a ∧ app operator a ≤ a ∧
      ¬ app a (Algebra.denote .b) ≤ Algebra.denote .identity := by
  refine ⟨Algebra.pair div TOP, ProodNatural.pair _ _, operator_divTop_le, ?_⟩
  intro h
  rw [pair_apply] at h
  have ht := app_mono h (le_refl (⊥ : Behavior))
  change app (Algebra.comp div TOP) ⊥ ≤ app (Algebra.denote .identity) ⊥ at ht
  rw [comp_apply, top_apply, div_top, Observation.Behavior.identity_apply] at ht
  exact (not_le_of_gt bot_lt_top) ht

/-! ### Nat fails: A joined with a probe -/

/-- `z x = x TOP`. -/
def z : Behavior := evalAt TOP

def qTerm : Term := Expr.closeFin
  ((.app (.app (.app (.var 0) (.const .bottom)) (.const .bottom)) (.const (.evalAt .top)) :
    Expr (Fin 1)).bindFin)

/-- `q f = f ⊥ ⊥ z`. -/
def q : Behavior := Algebra.denote qTerm

def u : Behavior := aConstructor ⊔ q

theorem u_app (f : Behavior) : app u f = app aConstructor f ⊔ app q f := sup_app _ _ _

theorem q_apply (f : Behavior) : app q f = app (app (app f ⊥) ⊥) z := by
  have hz : (Algebra.denote (.evalAt .top) : Behavior) = z := by
    change app (Algebra.denote .continuation) (Algebra.denote .top) = app continuation TOP
    rw [denote_top]
    rfl
  simp only [q, qTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom, hz]
  rfl

private theorem hA : Completion.embed aConstructor ≤ Completion.A := Completion.aConstructor_eq_A.le

/-- Widening with `A ⊔ q` preserves admissibility. -/
theorem widen_u_admissible {r s : Behavior} (hrs : Algebra.Admissible r s) :
    Algebra.Admissible (app (app (Algebra.denote retractStepTerm) u) r)
      (app (Algebra.denote sectionStep) s) := by
  have hr := (Algebra.admissible_iff r s).mp hrs
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app (app (app (Algebra.denote retractStepTerm) u) r)
    (app (app (Algebra.denote sectionStep) s) x) ≤ x
  rw [retractStep_apply, u_app]
  refine sup_le ?_ (sup_le ?_ ?_)
  · rw [sectionStep_apply]
    refine le_trans (app_mono (hr _) le_rfl) (le_of_eq ?_)
    exact ASimple.pair_kk x TOP
  · rw [app_eq_bot_of_embed_le_A hA]
    · exact _root_.bot_le
    intro r' s' hrs'
    apply le_antisymm _ _root_.bot_le
    rw [check_apply, sectionStep_apply]
    refine le_trans (app_mono (hr _) le_rfl) ?_
    rw [pair_kk_app]
    exact (Algebra.admissible_iff r' s').mp hrs' ⊥
  · rw [q_apply, check_apply, bot_apply, sectionStep_apply]
    refine le_trans (app_mono (app_mono (hr _) le_rfl) le_rfl) ?_
    rw [pair_kk_app, bot_apply, bot_apply]
    exact _root_.bot_le

theorem u_check_bot : app u (app (app (Algebra.denote checkTerm) ⊥) TOP) = ⊥ := by
  rw [u_app, q_apply, check_apply, bot_apply, bot_apply, bot_apply, sup_bot_eq]
  apply app_eq_bot_of_embed_le_A hA
  intro r' s' _
  rw [check_apply, bot_apply, bot_apply]

theorem operator_u_le : app operator u ≤ u := by
  rw [operator_apply]
  apply sup_le
  · exact (pair_le_aConstructor Algebra.admissible_identity).trans le_sup_left
  · rw [u_app]
    apply sup_le
    · refine le_trans ?_ le_sup_left
      apply (aConstructor_head_le_iff _ [] aConstructor).mpr
      intro r s hrs
      change app (app (app (Algebra.denote widenTerm) u) r) s ≤ aConstructor
      rw [widen_apply]
      exact pair_le_aConstructor (widen_u_admissible hrs)
    · rw [q_apply, widen_apply, pair_apply, z, evalAt_apply, retractStep_apply, bot_apply,
        bot_apply, bot_sup_eq, u_check_bot, bot_apply]
      exact _root_.bot_le

theorem u_b : app u (Algebra.denote .b) ≤ Algebra.denote .identity := by
  rw [u_app, q_apply]
  refine sup_le ALeastnessExample.a_b.le ?_
  have hb : app (app (Algebra.denote .b) (⊥ : Behavior)) ⊥ = ⊥ := by
    apply ext
    intro x
    change app (Algebra.comp ⊥ ⊥) x = app ⊥ x
    rw [comp_apply, bot_apply, bot_apply]
  rw [hb, bot_apply]
  exact _root_.bot_le

theorem not_proodNatural : ¬ ProodNatural u := by
  intro hn
  let g : Behavior := app (Algebra.denote .k) (Algebra.denote .identity)
  have h := hn g ⊥
  have hq : z ≤ app u (app (app (Algebra.denote .b) (app (Algebra.denote .b) g)) ⊥) := by
    rw [u_app, q_apply]
    refine le_trans (le_of_eq ?_) le_sup_right
    change z = app (app (app (Algebra.comp (app (Algebra.denote .b) g) ⊥) ⊥) ⊥) z
    rw [comp_apply, bot_apply]
    change z = app (app (Algebra.comp g ⊥) ⊥) z
    rw [comp_apply, bot_apply, k_apply, Observation.Behavior.identity_apply]
  have hle := hq.trans h
  rw [k_apply] at hle
  have ht := app_mono (app_mono (app_mono hle (le_refl (Algebra.denote .k : Behavior)))
    (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
  rw [z, evalAt_apply, k_apply, top_apply, Observation.Behavior.identity_apply, k_apply] at ht
  exact (not_le_of_gt bot_lt_top) ht

/-- `A ⊔ q` satisfies Comp and Fix and fails Nat. -/
theorem fix_nat_independent :
    ∃ a : Behavior, app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
      app operator a ≤ a ∧ ¬ ProodNatural a :=
  ⟨u, u_b, operator_u_le, not_proodNatural⟩

end Hstar.Observation.Behavior.AFixIndependence
