module

public import Hstar.EGraph.QuerySavings

/-!
# Rejecting a storage target from the marginal effect of one sound equation

A large enough newly merged row gives a negative certificate without
computing the semantic quotient or distinguishing every pair.
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Compression Horn Hstar.Diffusion.Quadratic

variable {u args : Finset Term} {rs : Finset Rule} {w : Work} {f : Term}

theorem eta_gap (names : Nat) (hw : Covered w u)
    (sound : ∀ r ∈ rs, r.Sound) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term)) :
    optimal names w + (common f (expand f) args w).card ≤ nodes names w (row u rs) := by
  classical
  have hs : ∀ r ∈ rs ∪ etaRules, r.Sound := by
    intro r hr
    exact (Finset.mem_union.mp hr).elim (sound r) (eta_sound r)
  have ho : optimal names w ≤ nodes names w (row u (rs ∪ etaRules)) :=
    nodes_le hw _ _ (row_sound hs)
  have hi := distinct.mono (show (common f (expand f) args w : Set Term) ⊆ args from
    fun _ ha => (Finset.mem_filter.mp ha).1)
  have hh := eta_savings names hw hf hg before (common f (expand f) args w)
    fun _ ha => (Finset.mem_filter.mp ha).2
  rw [Finset.card_image_of_injOn hi] at hh
  exact (Nat.add_le_add_right ho _).trans hh

theorem reject (names : Nat) (hw : Covered w u)
    (sound : ∀ r ∈ rs, r.Sound) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term))
    (large : nodes names w (row u rs) < 11 * (common f (expand f) args w).card) :
    11 * optimal names w < 10 * nodes names w (row u rs) := by
  have := eta_gap names hw sound hf hg before distinct
  omega

theorem pass_risk {Q : Type} (p : Law Q) (emit : Q → Work) (n names d : Nat)
    (hw : Covered w u) (inside : ∀ q, emit q ⊆ w)
    (sound : ∀ r ∈ rs, r.Sound) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term))
    (large : nodes names w (row u rs) + 11 * d < 11 * args.card + 11) :
    expectStream p n (fun qs =>
      if 10 * nodes names (retained emit qs) (row u rs) ≤ 11 * optimal names (retained emit qs)
      then 1 else 0) * d ≤
        ∑ a ∈ args, (miss p emit (f, a) ^ n + miss p emit (expand f, a) ^ n) := by
  let D := fun qs => common f (expand f) args (retained emit qs)
  have he : args.card - (∑ a ∈ args, (miss p emit (f, a) ^ n +
      miss p emit (expand f, a) ^ n)) ≤ expectStream p n (fun qs => ((D qs).card : ℝ)) := by
    have hh := expected_common (f := f) (g := expand f) p emit args n
    simpa only [sub_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one] using hh
  rw [sub_le_comm] at he
  refine le_trans ?_ he
  rw [le_sub_iff_add_le, ← expectStream_mul_const, ← expectStream_add]
  refine le_trans ?_ (expectStream_const p n (args.card : ℝ)).le
  apply expectStream_mono
  intro qs _
  split
  · next pass =>
    have hs := retained_subset inside qs
    have hc := eta_gap names (w := retained emit qs) (u := u)
      (Finset.Subset.trans hs hw) sound hf hg before distinct
    have hn := nodes_subset hs (row u rs) names
    have ht : d + (D qs).card ≤ args.card := by unfold D; omega
    rw [one_mul]
    exact_mod_cast ht
  · rw [zero_mul, zero_add]
    exact_mod_cast (Finset.card_le_card (show D qs ⊆ args from Finset.filter_subset _ _))

/-- A stronger offline theory gives a negative certificate even without
knowing which rules produced the mergers. -/
theorem reject_by_comparison {ss : Finset Rule} (names : Nat) (hw : Covered w u)
    (sound : ∀ r ∈ ss, r.Sound)
    (check : 11 * nodes names w (row u ss) < 10 * nodes names w (row u rs)) :
    11 * optimal names w < 10 * nodes names w (row u rs) := by
  classical
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 11 (nodes_le hw _ _ (row_sound sound))) check

/-- A probability bound using only the frequency of the two affected rows.
Unrelated rare keys need no coverage guarantee. -/
theorem uniform_pass_risk {Q : Type} (p : Law Q) (emit : Q → Work) (n names d : Nat)
    (hw : Covered w u) (inside : ∀ q, emit q ⊆ w)
    (sound : ∀ r ∈ rs, r.Sound) (hf : f ∈ u) (hg : expand f ∈ u)
    (before : row u rs f ≠ row u rs (expand f))
    (distinct : Set.InjOn (row u rs) (args : Set Term))
    (large : nodes names w (row u rs) + 11 * d < 11 * args.card + 11)
    (r : ℝ) (h : ∀ a ∈ args, miss p emit (f, a) ≤ r ∧ miss p emit (expand f, a) ≤ r) :
    expectStream p n (fun qs =>
      if 10 * nodes names (retained emit qs) (row u rs) ≤ 11 * optimal names (retained emit qs)
      then 1 else 0) * d ≤ args.card * (2 * r ^ n) := by
  refine (pass_risk p emit n names d hw inside sound hf hg before distinct large).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [two_mul]
  exact add_le_add (pow_le_pow_left₀ (miss_bounds _ _ _).1 (h a ha).1 n)
    (pow_le_pow_left₀ (miss_bounds _ _ _).1 (h a ha).2 n)

end Hstar.EGraph.Occupancy
