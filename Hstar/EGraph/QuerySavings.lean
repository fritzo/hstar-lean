module

public import Hstar.EGraph.GrammarStorage
public import Hstar.EGraph.Marginal
import Hstar.EGraph.Subterm

/-!
# Expected marginal savings from a Horn rule on sampled applications
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Hstar.Diffusion.Quadratic Compression Horn

variable {Q : Type} {f g : Term}

def common (f g : Term) (args : Finset Term) (s : Work) :=
  args.filter fun a => (f, a) ∈ s ∧ (g, a) ∈ s

theorem expected_common (p : Law Q) (emit : Q → Work) (args : Finset Term) (n : Nat) :
    (∑ a ∈ args, (1 - miss p emit (f, a) ^ n - miss p emit (g, a) ^ n)) ≤
      expectStream p n (fun qs => ((common f g args (retained emit qs)).card : ℝ)) := by
  induction args using Finset.induction_on with
  | empty => simp [common, expectStream_const]
  | @insert a s ha ih =>
    have e (qs : List Q) :
        ((common f g (insert a s) (retained emit qs)).card : ℝ) =
          (if (f, a) ∈ retained emit qs ∧ (g, a) ∈ retained emit qs then 1 else 0) +
          ((common f g s (retained emit qs)).card : ℝ) := by
      unfold common
      rw [Finset.filter_insert]
      split <;> simp [ha, add_comm]
    simp only [e, expectStream_add, Finset.sum_insert ha]
    refine add_le_add ?_ ih
    rw [sub_le_iff_le_add, ← present, ← absent, ← expectStream_add]
    apply expectStream_mono
    intro qs _
    split_ifs <;> first | norm_num; done | grind

def meanNodes {X : Type} [DecidableEq X] (p : Law Q) (emit : Q → Work)
    (n names : Nat) (key : Term → X) :=
  expectStream p n (fun qs => (nodes names (retained emit qs) key : ℝ))

variable {u args : Finset Term} {rs : Finset Rule} {w : Work}

theorem sampled_eta (p : Law Q) (emit : Q → Work) (n names : Nat)
    (hw : ∀ q, Covered (emit q) u) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term)) :
    meanNodes p emit n names (row u (rs ∪ etaRules)) +
      (∑ a ∈ args, (1 - miss p emit (f, a) ^ n - miss p emit (expand f, a) ^ n)) ≤
      meanNodes p emit n names (row u rs) := by
  refine (add_le_add (le_refl _) (expected_common p emit args n)).trans ?_
  unfold meanNodes
  rw [← expectStream_add]
  apply expectStream_mono
  intro qs _
  let s := retained emit qs
  have hc : Covered s u := retained_subset (w := u ×ˢ u) hw qs
  have hi := distinct.mono (show (common f (expand f) args s : Set Term) ⊆ args from
    fun _ ha => (Finset.mem_filter.mp ha).1)
  have hh := eta_savings names hc hf hg before (common f (expand f) args s)
    fun _ ha => (Finset.mem_filter.mp ha).2
  rw [Finset.card_image_of_injOn hi] at hh
  exact_mod_cast hh

theorem uniform_eta (p : Law Q) (emit : Q → Work) (n names : Nat)
    (hw : ∀ q, Covered (emit q) u) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term))
    (r : ℝ) (h : ∀ a ∈ args, miss p emit (f, a) ≤ r ∧ miss p emit (expand f, a) ≤ r) :
    meanNodes p emit n names (row u (rs ∪ etaRules)) +
      args.card * (1 - 2 * r ^ n) ≤ meanNodes p emit n names (row u rs) := by
  refine le_trans (add_le_add (le_refl _) ?_) (sampled_eta p emit n names hw hf hg before distinct)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  have h₁ := pow_le_pow_left₀ (miss_bounds p emit (f, a)).1 (h a ha).1 n
  have h₂ := pow_le_pow_left₀ (miss_bounds p emit (expand f, a)).1 (h a ha).2 n
  linarith

variable {A : Type} {G : Grammar A Unit} {dict : A → Term} {b : ℝ}

theorem Floor.critical_savings (h : Floor G dict b) (hp : 1 ≤ 2 * G.p)
    {k m : Nat} (size : ∀ a ∈ w, choices (.app a.1 a.2) ≤ k)
    (deep : 2 ≤ m * Real.sqrt (b ^ k)) (n names : Nat)
    (hw : Covered w u) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term))
    (both : ∀ a ∈ args, (f, a) ∈ w ∧ (expand f, a) ∈ w) :
    let p := evolve G (programs dict) (k + m)
    meanNodes p (requests w) n names (row u (rs ∪ etaRules)) +
      args.card * (1 - 2 * (1 - Real.sqrt (b ^ k)) ^ n) ≤
      meanNodes p (requests w) n names (row u rs) := by
  let p := evolve G (programs dict) (k + m)
  have hm (a : Term × Term) (ha : a ∈ w) :
      miss p (requests w) a ≤ 1 - Real.sqrt (b ^ k) := by
    have hb := h.pos
    have ht := mul_le_mul_of_nonneg_right deep (Real.sqrt_nonneg (b ^ k))
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)] at ht
    have he : Real.sqrt (b ^ k) ≤ m * b ^ k / 2 := by linarith
    have hd := h.discovery hp (size a ha) m
    rw [min_eq_right he, le_sub_comm] at hd
    simp only [miss, requests, Finset.mem_inter, ha, true_and]
    exact hd
  exact uniform_eta p _ n names (fun q => Finset.Subset.trans (within w q) hw)
    hf hg before distinct _ fun a ha => ⟨hm _ (both a ha).1, hm _ (both a ha).2⟩

end Hstar.EGraph.Occupancy
