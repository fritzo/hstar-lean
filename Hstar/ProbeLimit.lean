module

public import Hstar.ProbeTable
import Hstar.Oracle.Transfer
import Mathlib.Analysis.Normed.Group.Tannery

/-! # A limit of experimental answers outside the observation completion -/

@[expose] public section

namespace Hstar.Observation.Completion

open Filter Topology
open Behavior (lhsAccepts)

local notation "TOP" => (Top.top : Behavior)

/-- Each probe eventually gets its final answer. -/
def Settles (f : ℕ → Behavior) (T : Set Term) : Prop :=
  ∀ p, ∀ᶠ n in atTop, lhsAccepts p (f n) ↔ p ∈ T

/-- Every completed value is the limit of pure predictions from below. -/
theorem exists_settles (X : Completion) :
    ∃ f : ℕ → Behavior, (∀ n, embed (f n) ≤ X) ∧ Settles f (answers X) := by
  choose f hf hs using fun n => answers_finite X (Term.depthTerms n)
  exact ⟨f, hf, fun p => (eventually_ge_atTop p.depth).mono fun n hn =>
    hs n p (Term.mem_depthTerms.mpr hn)⟩

/-- A prediction table is realizable exactly when some converging sequence
can retain every earlier success. -/
theorem exists_answers_iff_monotone (T : Set Term) :
    (∃ X, answers X = T) ↔ ∃ f, Monotone f ∧ Settles f T := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨g, hg, hs⟩ := exists_settles X
    let f (n : ℕ) : Behavior := Nat.recOn n (g 0) (fun k y => y ⊔ g (k + 1))
    have hf (n : ℕ) : embed (f n) ≤ X ∧ g n ≤ f n := by
      induction n with
      | zero => exact ⟨hg 0, le_rfl⟩
      | succ n ih => exact ⟨(embed_sup_le_iff _ _ _).mpr ⟨ih.1, hg _⟩, le_sup_right⟩
    refine ⟨f, monotone_nat_of_le_succ (fun _ => le_sup_left), fun p => ?_⟩
    filter_upwards [hs p] with n hn
    exact ⟨fun h => ⟨_, (hf n).1, h⟩, fun h => Behavior.lhsAccepts_mono _ (hf n).2 (hn.mpr h)⟩
  · rintro ⟨f, hm, hs⟩
    refine ⟨⨆ n, embed (f n), Set.ext fun p => ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, hp⟩
      by_contra h
      have he := embed_app_le_iSup hm.directed_le (Algebra.denote p) hy
      have hb (n : ℕ) : Behavior.app (Algebra.denote p) (f n) = ⊥ := by
        by_contra hn
        obtain ⟨m, ha, hnm⟩ := ((hs p).and (eventually_ge_atTop n)).exists
        exact h (ha.mp (Behavior.lhsAccepts_mono p (hm hnm) hn))
      simp only [hb, iSup_const, embed_le_iff] at he
      exact hp (le_bot_iff.mp he)
    · intro h
      obtain ⟨n, hn⟩ := (hs p).exists
      exact ⟨_, le_iSup (fun m => embed (f m)) n, hn.mpr h⟩

/-- Stabilization is exactly vanishing probability of a wrong prediction. -/
theorem settles_iff {G : Diffusion.GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
    (f : ℕ → Behavior) (T : Set Term) :
    Settles f T ↔ Tendsto (fun n => G.probeMass fun p =>
      ¬ (lhsAccepts p (f n) ↔ p ∈ T)) atTop (𝓝 0) := by
  classical
  constructor
  · intro h
    let a (n : ℕ) (p : Term) := if ¬ (lhsAccepts p (f n) ↔ p ∈ T) then G.infiniteMass p else 0
    have hp (p : Term) : Tendsto (fun n => a n p) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [h p] with n hn
      simp [a, hn]
    have hb (n : ℕ) (p : Term) : ‖a n p‖ ≤ G.infiniteMass p := by
      unfold a
      split <;> simp [Real.norm_eq_abs, abs_of_pos (G.infiniteMass_pos critical p),
        (G.infiniteMass_pos critical p).le]
    have he := tendsto_tsum_of_dominated_convergence (G.summable_infiniteMass critical)
      hp (Eventually.of_forall hb)
    rw [tsum_zero] at he
    apply he.congr'
    refine Eventually.of_forall fun n => tsum_congr fun p => ?_
    by_cases h : lhsAccepts p (f n) ↔ p ∈ T <;> simp [a, h]
  · intro h p
    filter_upwards [h.eventually (gt_mem_nhds (G.infiniteMass_pos critical p))] with n hn
    by_contra he
    exact (not_lt_of_ge (G.probeMass_ge_of_mem critical
      (P := fun q => ¬ (lhsAccepts q (f n) ↔ q ∈ T)) he)) hn

private theorem subsequence (f : ℕ → Behavior) :
    ∃ (T : Set Term) (k : ℕ → ℕ), StrictMono k ∧ Settles (f ∘ k) T := by
  classical
  have : Countable Term := by
    have h : (Set.univ : Set Term) ⊆ ⋃ n, (Term.depthTerms n : Set Term) :=
      fun t _ => Set.mem_iUnion.mpr ⟨t.depth, Term.mem_depthTerms.mpr le_rfl⟩
    exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun n =>
      (Term.depthTerms n).countable_toSet).mono h)
  let b (n : ℕ) (p : Term) : Bool := decide (lhsAccepts p (f n))
  obtain ⟨t, k, hk, ht⟩ := CompactSpace.tendsto_subseq b
  refine ⟨{p | t p = true}, k, hk, fun p => ?_⟩
  have h := (tendsto_pi_nhds.mp ht p).eventually
    (show ∀ᶠ a in 𝓝 (t p), a = t p by simp [nhds_discrete])
  filter_upwards [h] with n hn
  change b (k n) p = t p at hn
  change lhsAccepts p (f (k n)) ↔ t p = true
  rw [← hn]
  simp [b]

private theorem test (x : Behavior) :
    ∃ p : Term, ∀ f, lhsAccepts p f ↔ Behavior.app f x ≠ ⊥ := by
  obtain ⟨p, hp⟩ := Behavior.exists_term (Behavior.box x)
  exact ⟨p, fun f => by rw [lhsAccepts, hp, Behavior.box_apply]⟩

/-- Some limiting yes answer has no pure explanation consistent with the other bits. -/
theorem exists_unexplained_success :
    ∃ (f : ℕ → Behavior) (T : Set Term), Settles f T ∧
      ∃ p ∈ T, ∀ x, Fits T x → ¬ lhsAccepts p x := by
  obtain ⟨t, hm, hn, ht⟩ := not_compact_top
  choose c hc hd using fun n => Behavior.exists_lhs_separator
    (show ¬ TOP ≤ t n from fun h => hn n (le_antisymm _root_.le_top h))
  let f (n : ℕ) : Behavior := Algebra.denote (c n)
  obtain ⟨T, k, hk, h⟩ := subsequence f
  obtain ⟨p, hp⟩ := test TOP
  obtain ⟨n, hpn⟩ := (h p).exists
  refine ⟨_, T, h, p, hpn.mp ((hp _).mpr (hc (k n))), ?_⟩
  intro x hx ha
  have he := embed_app_le_iSup hm.directed_le x ht.ge
  have hb (m : ℕ) : Behavior.app x (t m) = ⊥ := by
    by_contra hne
    obtain ⟨q, hq⟩ := test (t m)
    have hmem := hx q ((hq _).mpr hne)
    obtain ⟨i, hi, hmi⟩ := ((h q).and (eventually_ge_atTop m)).exists
    exact hd (k i) (Behavior.lhsAccepts_mono _ (hm (hmi.trans (hk.id_le i)))
      ((hq _).mp (hi.mpr hmem)))
  simp only [hb, iSup_const, embed_le_iff] at he
  exact (hp _).mp ha (le_bot_iff.mp he)

/-- Even exact stabilization at every fixed experiment need not yield a value. -/
theorem exists_unrealized_limit :
    ∃ (f : ℕ → Behavior) (T : Set Term), Settles f T ∧ ¬ ∃ X, answers X = T := by
  obtain ⟨f, T, h, p, hp, hn⟩ := exists_unexplained_success
  refine ⟨f, T, h, ?_⟩
  rintro ⟨X, rfl⟩
  obtain ⟨x, hx, ha⟩ := hp
  exact hn x ((fits_answers X x).mpr hx) ha

end Hstar.Observation.Completion
