module

public import Hstar.ForMathlib.MarkovQuotient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Variational constants of finite reversible quotients

The spectral gap and log-Sobolev constant are infima of energy ratios.
The ratios for the quotient agree exactly with the ratios on the original
chain restricted to functions constant on the fibers of the quotient map.
-/

@[expose] public section

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

/-- The stationary mean of the squared deviation from the mean of `f`. -/
noncomputable def variance (f : α → ℝ) : ℝ := C.mean (fun x => (f x - C.mean f) ^ 2)

/-- The stationary entropy of `f²`, using natural logarithms and the
convention that zero times its logarithm contributes zero. -/
noncomputable def entropy (f : α → ℝ) : ℝ :=
  C.mean (fun x => f x ^ 2 * Real.log (f x ^ 2)) -
    C.mean (fun x => f x ^ 2) * Real.log (C.mean (fun x => f x ^ 2))

/-- The infimum of energy divided by variance over functions of positive variance.
The value is positive infinity if there are no such functions. -/
noncomputable def spectralGap : EReal :=
  ⨅ f : {f : α → ℝ // 0 < C.variance f},
    ((C.dirichlet f.val f.val / C.variance f.val : ℝ) : EReal)

/-- The Diaconis–Saloff-Coste log-Sobolev constant, using energy divided by the
entropy of `f²`. The value is positive infinity if the admissible set is empty. -/
noncomputable def logSobolevConst : EReal :=
  ⨅ f : {f : α → ℝ // 0 < C.entropy f},
    ((C.dirichlet f.val f.val / C.entropy f.val : ℝ) : EReal)

theorem quotient_variance (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) :
    (C.quotient q hq).variance f = C.variance (f ∘ q) := by
  simp only [variance, C.quotient_mean, Function.comp_def]

theorem quotient_entropy (q : α → β) (hq : Function.Surjective q) (f : β → ℝ) :
    (C.quotient q hq).entropy f = C.entropy (f ∘ q) := by
  simp only [entropy, C.quotient_mean, Function.comp_def]

theorem spectralGap_le_quotient (q : α → β) (hq : Function.Surjective q) :
    C.spectralGap ≤ (C.quotient q hq).spectralGap := by
  refine le_iInf fun f => ?_
  change C.spectralGap ≤ ((C.quotient q hq).dirichlet f.val f.val /
    (C.quotient q hq).variance f.val : ℝ)
  rw [C.quotient_dirichlet, C.quotient_variance]
  let lifted : {g : α → ℝ // 0 < C.variance g} :=
    ⟨f.val ∘ q, C.quotient_variance q hq f.val ▸ f.property⟩
  let ratio (g : {g : α → ℝ // 0 < C.variance g}) : EReal :=
    ↑(C.dirichlet g.val g.val / C.variance g.val)
  have bound : (⨅ g, ratio g) ≤ ratio lifted := iInf_le ratio lifted
  change (⨅ g, ratio g) ≤ ratio lifted
  exact bound

/-- A bijective quotient simply relabels the states. -/
theorem spectralGap_quotient_eq_of_bijective (q : α → β) (hq : Function.Bijective q) :
    (C.quotient q hq.surjective).spectralGap = C.spectralGap := by
  apply le_antisymm _ (C.spectralGap_le_quotient q hq.surjective)
  refine le_iInf fun f => ?_
  let e : α ≃ β := Equiv.ofBijective q hq
  let g : β → ℝ := f.val ∘ e.symm
  have pull : g ∘ q = f.val := by
    funext x
    change f.val (e.symm (e x)) = f.val x
    rw [e.symm_apply_apply]
  have var : (C.quotient q hq.surjective).variance g = C.variance f.val := by
    rw [C.quotient_variance, pull]
  have admissible : 0 < (C.quotient q hq.surjective).variance g := var ▸ f.property
  let ratio (k : {k // 0 < (C.quotient q hq.surjective).variance k}) : EReal :=
    (((C.quotient q hq.surjective).dirichlet k.val k.val /
      (C.quotient q hq.surjective).variance k.val : ℝ) : EReal)
  refine (iInf_le ratio ⟨g, admissible⟩).trans_eq ?_
  dsimp only [ratio]
  rw [C.quotient_dirichlet, pull, var]

theorem logSobolevConst_le_quotient (q : α → β) (hq : Function.Surjective q) :
    C.logSobolevConst ≤ (C.quotient q hq).logSobolevConst := by
  refine le_iInf fun f => ?_
  change C.logSobolevConst ≤ ((C.quotient q hq).dirichlet f.val f.val /
    (C.quotient q hq).entropy f.val : ℝ)
  rw [C.quotient_dirichlet, C.quotient_entropy]
  let lifted : {g : α → ℝ // 0 < C.entropy g} :=
    ⟨f.val ∘ q, C.quotient_entropy q hq f.val ▸ f.property⟩
  let ratio (g : {g : α → ℝ // 0 < C.entropy g}) : EReal :=
    ↑(C.dirichlet g.val g.val / C.entropy g.val)
  have bound : (⨅ g, ratio g) ≤ ratio lifted := iInf_le ratio lifted
  change (⨅ g, ratio g) ≤ ratio lifted
  exact bound

theorem spectralGap_le_quotientIdempotent (t : α → α) (ht : ∀ x, t (t x) = t x)
    [Fintype {x // t x = x}] : C.spectralGap ≤ (C.quotientIdempotent t ht).spectralGap :=
  C.spectralGap_le_quotient (β := {x // t x = x}) (fun x => ⟨t x, ht x⟩)
    (fun x => ⟨x.val, Subtype.ext x.property⟩)

theorem logSobolevConst_le_quotientIdempotent (t : α → α) (ht : ∀ x, t (t x) = t x)
    [Fintype {x // t x = x}] : C.logSobolevConst ≤ (C.quotientIdempotent t ht).logSobolevConst :=
  C.logSobolevConst_le_quotient (β := {x // t x = x}) (fun x => ⟨t x, ht x⟩)
    (fun x => ⟨x.val, Subtype.ext x.property⟩)

end Hstar.ReversibleChain
