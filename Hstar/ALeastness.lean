module

public import Hstar.AApplications
public import Hstar.AlgebraicCasts
import Hstar.AlgebraicTypes
public import Mathlib.Data.List.TFAE
import Hstar.AdjointPairs
import Mathlib.Tactic.TFAE

/-!
# Semantic leastness from the current A theory

Write `r ∘ s` for composition, `I` for identity, `B r s = r ∘ s`,
and `PAIR r s f = f r s`. A pair is admissible when `r ∘ s ≤ I`.
The symbols `⊥`, `⊤`, and `⊔` denote bottom, top, and binary join.
`DIV` is the greatest strict function, meaning a function sending bottom
to bottom. Here `aConstructor` is the verified finite implementation of A.

For any concrete definable behavior a, three current source rules imply
`a ≤ aConstructor`: the callback bound, `a B ≤ I`, and the argument-position
inequality. The latter is precisely `ProodNatural a`, the product naturality
condition. Admissible-pair inclusion then gives equality and leastness.

This is a conditional theorem in concrete observational semantics, using
finite constructor rounding. It is not a derivation in the abstract theory
alone, nor a bound on the cost of Pomagma inference. No new source rule is
assumed. In particular, the theorem rules out a strictly larger *definable*
interpretation satisfying all current source rules in these semantics.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior

private theorem proodConstructorJoin_le_aConstructor {v a : Behavior}
    (hv : Polynomial.ConstructorJoin proodArity v)
    (ha : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (hva : v ≤ a) : v ≤ aConstructor := by
  induction hv with
  | bot => exact _root_.bot_le
  | @head v i xs hlen heval =>
    have hn : xs.length = 2 := hlen
    cases xs with
    | nil => simp at hn
    | cons r xs =>
      cases xs with
      | nil => simp at hn
      | cons s xs =>
        have hz : xs = [] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hn; omega)
        subst xs
        have he : v = Algebra.pair r s := by
          apply ext
          intro h
          have hh := heval (fun _ => h)
          simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
            List.reverse_nil, List.nil_append, applyList, pair_apply] using hh
        have hadm : Algebra.Admissible r s := by
          have h := (app_mono hva (le_refl (Algebra.denote .b : Behavior))).trans ha
          rw [he, pair_apply] at h
          exact h
        rw [he]
        apply Algebra.le_of_app_le
        intro f
        change app (Algebra.pair r s) f ≤ app aConstructor f
        rw [pair_apply]
        exact (aConstructor_head_le_iff f [] (app aConstructor f)).mp
          le_rfl r s hadm
  | @sup v w hv hw ihv ihw =>
    exact sup_le (ihv (le_sup_left.trans hva)) (ihw (le_sup_right.trans hva))

/-- Proper natural products with admissible composition contain only A
observations. The product envelope is the Church pair of two top values. -/
theorem le_aConstructor_of_proodNatural {a : Behavior}
    (henv : a ≤ proodEnvelope)
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (hnat : ProodNatural a) : a ≤ aConstructor := by
  have hfix := hnat.fixed
  have hvalid := (prood_valid_iff a).mpr ((proodErase_le_identity_iff a).mpr henv)
  have h : app rawProod a ≤ aConstructor := by
    apply Polynomial.Cast.le_of_constructor_joins proodCast hvalid
    intro v hv hvle
    exact proodConstructorJoin_le_aConstructor hv hb (hvle.trans_eq hfix)
  rwa [hfix] at h

/-- Three hypotheses taken directly from a.theory, with its ABIND notation
expanded. The last callback is λr s. g (f r s). -/
theorem le_aConstructor_of_aTheory {a : Behavior}
    (hbound : ∀ f, app a f ≤ app (app f div) ⊤)
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (harg : ∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f)) : a ≤ aConstructor := by
  apply le_aConstructor_of_proodNatural _ hb harg
  apply Algebra.le_of_app_le
  intro f
  change app a f ≤ app proodEnvelope f
  rw [proodEnvelope_apply]
  exact (hbound f).trans (app_mono (app_mono le_rfl _root_.le_top) le_rfl)

/-- The composition test and product naturality already imply the
callback bound in the concrete observational algebra. -/
theorem aTheory_bound_of_comp_natural {a : Behavior}
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (hnat : ProodNatural a) : ∀ f, app a f ≤ app (app f div) ⊤ := by
  have henv : a ≤ proodEnvelope := by
    by_contra h
    have ha := hnat.fixed.symm.trans (rawProod_raise_of_not_le_envelope h)
    rw [ha, top_apply] at hb
    have hbot := app_mono hb (le_refl (⊥ : Behavior))
    rw [top_apply, Behavior.identity_apply] at hbot
    exact (not_le_of_gt bot_lt_top) hbot
  intro f
  exact (app_mono (le_aConstructor_of_proodNatural henv hb hnat) le_rfl).trans
    ((aConstructor_head_le_iff f [] _).mpr fun r s h =>
      app_mono (app_mono le_rfl ((le_div_iff_strict r).mpr (admissible_strict h))) _root_.le_top)

/-- The semantic pair supremum is below every definable pair upper bound. -/
theorem aConstructor_le_of_pair_upper {z : Behavior}
    (hz : ∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ z) :
    aConstructor ≤ z := by
  apply Algebra.le_of_app_le
  intro f
  change app aConstructor f ≤ app z f
  apply (aConstructor_head_le_iff f [] (app z f)).mpr
  intro r s hadm
  have h := app_mono (hz r s hadm) (le_refl f)
  rwa [pair_apply] at h

/-- Current source rules imply leastness among concrete definable bounds. -/
theorem aTheory_least {a z : Behavior}
    (hbound : ∀ f, app a f ≤ app (app f div) ⊤)
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (harg : ∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f))
    (hz : ∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ z) : a ≤ z :=
  (le_aConstructor_of_aTheory hbound hb harg).trans (aConstructor_le_of_pair_upper hz)

/-- Adding the existing admissible-pair inclusion rule gives exact equality. -/
theorem eq_aConstructor_of_aTheory {a : Behavior}
    (hbound : ∀ f, app a f ≤ app (app f div) ⊤)
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (harg : ∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f))
    (hpair : ∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a) :
    a = aConstructor :=
  le_antisymm (le_aConstructor_of_aTheory hbound hb harg)
    (aConstructor_le_of_pair_upper hpair)

/-- The same source hypotheses identify the specified completed supremum,
not only the least definable upper bound. Application is used only on
concrete behaviors; no completed application operation is needed. -/
theorem embed_eq_A_of_aTheory {a : Behavior}
    (hbound : ∀ f, app a f ≤ app (app f div) ⊤)
    (hb : app a (Algebra.denote .b) ≤ Algebra.denote .identity)
    (harg : ∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f))
    (hpair : ∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a) :
    Completion.embed a = Completion.A := by
  rw [eq_aConstructor_of_aTheory hbound hb harg hpair]
  exact Completion.aConstructor_eq_A

/-- The source trailing-argument rule, allowing an extensionally equal
callback k, already entails the proposed equation a PAIR = a. -/
theorem apply_pair_eq_of_head_rule {a : Behavior}
    (hhead : ∀ f x k, (∀ r s, app (app k r) s = app (app (app f r) s) x) →
      app (app a f) x = app a k) : app a (Algebra.denote .pair) = a := by
  apply ext
  intro x
  apply hhead (Algebra.denote .pair) x x
  intro r s
  change app (app x r) s = app (Algebra.pair r s) x
  rw [pair_apply]

/-- The finite Horn specification of A from a.theory: the callback bound,
the composition test `a B ⊑ I`, the argument-position inequality, and
inclusion of every admissible pair. -/
def ASpec (a : Behavior) : Prop :=
  (∀ f, app a f ≤ app (app f div) ⊤) ∧
  app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
  (∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f)) ∧
  (∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ a)

private theorem callback_le_aConstructor (f r s : Behavior) (h : Algebra.Admissible r s) :
    app (app f r) s ≤ app aConstructor f :=
  (aConstructor_head_le_iff f [] (app aConstructor f)).mp le_rfl r s h

/-- The verified implementation satisfies its own Horn specification. -/
theorem aSpec_aConstructor : ASpec aConstructor := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    apply (aConstructor_head_le_iff f [] _).mpr
    intro r s h
    exact app_mono (app_mono le_rfl ((le_div_iff_strict r).mpr (admissible_strict h))) _root_.le_top
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    exact h
  · intro g f
    apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    change app (app (Algebra.comp (app (Algebra.denote .b) g) f) r) s ≤ _
    rw [comp_apply]
    change app (Algebra.comp g (app f r)) s ≤ _
    rw [comp_apply]
    exact app_mono le_rfl (callback_le_aConstructor f r s h)
  · intro r s h
    apply Algebra.le_of_app_le
    intro f
    change app (Algebra.pair r s) f ≤ app aConstructor f
    rw [pair_apply]
    exact callback_le_aConstructor f r s h

/-- A commutes with joins of callbacks. -/
theorem aConstructor_app_sup (f g : Behavior) :
    app aConstructor (f ⊔ g) = app aConstructor f ⊔ app aConstructor g := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    change app (app (f ⊔ g) r) s ≤ _
    rw [sup_app, sup_app]
    exact sup_le_sup (callback_le_aConstructor f r s h) (callback_le_aConstructor g r s h)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

/-- Three equivalent characterizations of A for a concrete behavior a:
the completed admissible-pair supremum, the explicit finite term, and the
finite Horn specification. -/
theorem a_tfae (a : Behavior) :
    List.TFAE [Completion.embed a = Completion.A, a = aConstructor, ASpec a] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h
      apply le_antisymm
      · apply (Completion.embed_le_iff _ _).mp
        rw [h]; exact Completion.aConstructor_eq_A.ge
      · apply (Completion.embed_le_iff _ _).mp
        rw [h]; exact Completion.aConstructor_eq_A.le
    · rintro rfl; exact Completion.aConstructor_eq_A
  tfae_have 3 → 2 := fun ⟨h1, h2, h3, h4⟩ => eq_aConstructor_of_aTheory h1 h2 h3 h4
  tfae_have 2 → 3 := by rintro rfl; exact aSpec_aConstructor
  tfae_finish

end Hstar.Observation.Behavior
