module

public import Hstar.Diffusion.BehavioralDepth
import Hstar.Pair.Enumeration

/-!
# Probe-side join group testing vs. passive SQ hardness

Joining probes on the left-hand side (`(c1 ⊔ c2) x`) yields exact disjunction
`lhsAccepts (probeJoin c1 c2) x ↔ lhsAccepts c1 x ∨ lhsAccepts c2 x`, with zero
nonlinear cross-talk (in sharp contrast to program-side joins in
`exists_mixed_probe_bonus_and_false_positive`).

This enables exact `J`-pooled group testing: locating an active probe among
`2 ^ m` candidates takes `m` adaptive evaluations. Combined with the explicit
linear-size `nestedPairProbe` family, this yields an exponential separation
between passive fixed-grammar statistical queries (whose signal decays as
`(4 * G.app * G.leafWeight) ^ (k + 1)` on hard `nestedPair` edges) and adaptive
`J`-pooled bisection.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- Join two closed left-hand-side probes using the `J` combinator. -/
def probeJoin (c1 c2 : Term) : Term := .app (.app .j c1) c2

/-- Exact disjunction on the probe side: joining two probes introduces zero
nonlinear cross-talk. -/
theorem lhsAccepts_probeJoin (c1 c2 : Term) (x : Behavior) :
    lhsAccepts (probeJoin c1 c2) x ↔ lhsAccepts c1 x ∨ lhsAccepts c2 x := by
  unfold lhsAccepts probeJoin
  change app (Algebra.denote c1 ⊔ Algebra.denote c2) x ≠ ⊥ ↔ _
  rw [sup_app, ne_eq, sup_eq_bot_iff, not_and_or]

/-- Pool a finite list of probes by iterated `J`-join. -/
def probePool : List Term → Term
  | [] => .bottom
  | [c] => c
  | c :: cs => probeJoin c (probePool cs)

/-- A pooled probe accepts `x` if and only if at least one member probe accepts `x`. -/
theorem lhsAccepts_probePool (cs : List Term) (x : Behavior) :
    lhsAccepts (probePool cs) x ↔ ∃ c ∈ cs, lhsAccepts c x := by
  induction cs with
  | nil =>
    simp only [probePool, lhsAccepts, denote_bottom, bot_apply, ne_eq, not_true_eq_false,
      List.not_mem_nil, false_and, exists_false]
  | cons c cs ih =>
    cases cs with
    | nil => simp [probePool]
    | cons c' cs' =>
      simp only [probePool, lhsAccepts_probeJoin, ih, List.mem_cons, exists_eq_or_imp]

/-- Balanced binary `J`-join of `2 ^ m` indexed probes. -/
def binaryPool : (m : Nat) → (Fin (2 ^ m) → Term) → Term
  | 0, ps => ps 0
  | m + 1, ps =>
    probeJoin
      (binaryPool m fun i => ps ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩)
      (binaryPool m fun i => ps ⟨2 ^ m + i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩)

/-- A balanced `J`-pool of `2 ^ m` probes accepts `x` iff some probe in the
pool accepts `x`. -/
theorem lhsAccepts_binaryPool (m : Nat) (ps : Fin (2 ^ m) → Term) (x : Behavior) :
    lhsAccepts (binaryPool m ps) x ↔ ∃ i : Fin (2 ^ m), lhsAccepts (ps i) x := by
  induction m with
  | zero =>
    simp only [binaryPool]
    constructor
    · intro h; exact ⟨0, h⟩
    · rintro ⟨i, hi⟩
      have : i = 0 := Fin.ext (by have := i.isLt; omega)
      rwa [← this]
  | succ m ih =>
    simp only [binaryPool, lhsAccepts_probeJoin, ih]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩, hi⟩
      · exact ⟨⟨2 ^ m + i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < 2 ^ m
      · exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
      · have hge : 2 ^ m ≤ i.val := Nat.le_of_not_lt hlt
        have hsub : i.val - 2 ^ m < 2 ^ m := by
          have hi' : i.val < 2 ^ m * 2 := by simpa [Nat.pow_succ] using i.isLt
          omega
        refine Or.inr ⟨⟨i.val - 2 ^ m, hsub⟩, ?_⟩
        convert hi using 2
        ext
        simp [Nat.add_sub_of_le hge]

/-- Adaptive `J`-pooled bisection over `2 ^ m` probes. Returns `(index, queries)`
where `queries` counts the exact number of oracle evaluations performed. -/
def adaptiveBisect : (m : Nat) → (Fin (2 ^ m) → Term) → (Term → Bool) → Fin (2 ^ m) × Nat
  | 0, _, _ => (0, 0)
  | m + 1, ps, oracle =>
    let left : Fin (2 ^ m) → Term :=
      fun i => ps ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩
    let right : Fin (2 ^ m) → Term :=
      fun i => ps ⟨2 ^ m + i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩
    if oracle (binaryPool m left) then
      let res := adaptiveBisect m left oracle
      (⟨res.1.val, by have := res.1.isLt; rw [Nat.pow_succ]; linarith⟩, res.2 + 1)
    else
      let res := adaptiveBisect m right oracle
      (⟨2 ^ m + res.1.val, by have := res.1.isLt; rw [Nat.pow_succ]; linarith⟩, res.2 + 1)

/-- `adaptiveBisect` always performs exactly `m` probe evaluations to search
`2 ^ m` probes. -/
theorem adaptiveBisect_queries (m : Nat) (ps : Fin (2 ^ m) → Term) (oracle : Term → Bool) :
    (adaptiveBisect m ps oracle).2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [adaptiveBisect]
    split <;> simp [ih]

/-- When `oracle` decides `lhsAccepts · x` and at least one of the `2 ^ m`
probes accepts `x`, `adaptiveBisect` locates an accepting probe in `m`
evaluations. -/
theorem adaptiveBisect_correct (m : Nat) (ps : Fin (2 ^ m) → Term) (x : Behavior)
    (oracle : Term → Bool) (horacle : ∀ c, oracle c = true ↔ lhsAccepts c x)
    (hex : ∃ i : Fin (2 ^ m), lhsAccepts (ps i) x) :
    lhsAccepts (ps (adaptiveBisect m ps oracle).1) x ∧
      (adaptiveBisect m ps oracle).2 = m := by
  refine ⟨?_, adaptiveBisect_queries m ps oracle⟩
  induction m with
  | zero =>
    obtain ⟨i, hi⟩ := hex
    have : i = 0 := Fin.ext (by have := i.isLt; omega)
    simpa [adaptiveBisect, this] using hi
  | succ m ih =>
    let left : Fin (2 ^ m) → Term :=
      fun i => ps ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩
    let right : Fin (2 ^ m) → Term :=
      fun i => ps ⟨2 ^ m + i.val, by have := i.isLt; rw [Nat.pow_succ]; linarith⟩
    unfold adaptiveBisect
    dsimp only
    split
    · rename_i hL
      have hexL : ∃ i : Fin (2 ^ m), lhsAccepts (left i) x :=
        (lhsAccepts_binaryPool m left x).mp ((horacle _).mp hL)
      exact ih left hexL
    · rename_i hL
      have hnoL : ¬ ∃ i : Fin (2 ^ m), lhsAccepts (left i) x := by
        intro h
        exact hL ((horacle _).mpr ((lhsAccepts_binaryPool m left x).mpr h))
      have hexR : ∃ i : Fin (2 ^ m), lhsAccepts (right i) x := by
        obtain ⟨i, hi⟩ := hex
        by_cases hlt : i.val < 2 ^ m
        · exact False.elim (hnoL ⟨⟨i.val, hlt⟩, hi⟩)
        · have hge : 2 ^ m ≤ i.val := Nat.le_of_not_lt hlt
          have hsub : i.val - 2 ^ m < 2 ^ m := by
            have hi' : i.val < 2 ^ m * 2 := by simpa [Nat.pow_succ] using i.isLt
            omega
          refine ⟨⟨i.val - 2 ^ m, hsub⟩, ?_⟩
          dsimp only [right]
          convert hi using 2
          ext
          simp [Nat.add_sub_of_le hge]
      exact ih right hexR

/-- Combinator applying its input to a fixed argument: `(S I (K a)) x = x a`. -/
def applyArgTerm (a : Term) : Term := .app (.app .s .identity) (.app .k a)

/-- Combinator composing two probes: `(S (K f) g) x = f (g x)`. -/
def composeProbeTerm (f g : Term) : Term := .app (.app .s (.app .k f)) g

/-- Explicit probe separating `nestedPair n` from `nestedPair (n + 1)`:
projects `n` times along the second field (`K I`) and then reads the first
field (`K`). -/
def nestedPairProbe : Nat → Term
  | 0 => applyArgTerm .k
  | n + 1 => composeProbeTerm (nestedPairProbe n) (applyArgTerm (.app .k .identity))

theorem nestedPairProbe_appCount (n : Nat) :
    (nestedPairProbe n).appCount = 11 * n + 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestedPairProbe, composeProbeTerm, applyArgTerm, Term.appCount, Term.identity] at ih ⊢
    omega

private theorem denote_applyArgTerm (a : Term) (x : Behavior) :
    app (Algebra.denote (applyArgTerm a)) x = app x (Algebra.denote a) := by
  refine (Algebra.s_apply (Algebra.denote .identity : Behavior)
    (app (Algebra.denote .k) (Algebra.denote a)) x).trans ?_
  rw [Algebra.identity_apply]
  exact congrArg (app x) (k_apply (Algebra.denote a) x)

private theorem denote_composeProbeTerm (f g : Term) (x : Behavior) :
    app (Algebra.denote (composeProbeTerm f g)) x =
      app (Algebra.denote f) (app (Algebra.denote g) x) := by
  refine (Algebra.s_apply (app (Algebra.denote .k) (Algebra.denote f) : Behavior)
    (Algebra.denote g) x).trans ?_
  exact congrArg (fun h => app h (app (Algebra.denote g) x)) (k_apply (Algebra.denote f) x)

/-- `nestedPairProbe n` accepts `nestedPair m` if and only if `n < m`. -/
theorem lhsAccepts_nestedPairProbe (n m : Nat) :
    lhsAccepts (nestedPairProbe n) (nestedPair m) ↔ n < m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [nestedPairProbe, lhsAccepts, nestedPair_zero, denote_applyArgTerm,
        bot_apply, ne_eq, not_true_eq_false, Nat.not_lt_zero]
    | succ m =>
      simp only [nestedPairProbe, lhsAccepts, nestedPair_succ, denote_applyArgTerm,
        pair_apply, Nat.zero_lt_succ, iff_true]
      rw [k_apply]
      exact _root_.top_ne_bot
  | succ n ih =>
    cases m with
    | zero =>
      simp only [nestedPairProbe, lhsAccepts, nestedPair_zero, denote_composeProbeTerm,
        denote_applyArgTerm, bot_apply, Nat.not_lt_zero, iff_false, not_not]
      have h0 : ¬ lhsAccepts (nestedPairProbe n) ⊥ := by
        simpa [nestedPair_zero] using (ih 0).not.mpr (Nat.not_lt_zero n)
      exact Classical.not_not.mp h0
    | succ m =>
      simp only [nestedPairProbe, lhsAccepts, nestedPair_succ, denote_composeProbeTerm,
        denote_applyArgTerm, pair_apply]
      have hsnd : app (app (Algebra.denote (.app .k .identity)) (⊤ : Behavior)) (nestedPair m) =
          nestedPair m := by
        change app (app (app (Algebra.denote .k) (Algebra.denote .identity)) (⊤ : Behavior))
          (nestedPair m) = nestedPair m
        rw [k_apply, identity_apply]
      rw [hsnd]
      exact (ih m).trans Nat.succ_lt_succ_iff.symm

end Hstar.Observation.Behavior

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

/-- Exponential separation between passive fixed-grammar statistical queries
and adaptive `J`-pooled bisection:
1. For any application budget `k`, there is an adjacent edge
   `(nestedPair n, nestedPair (n + 1))` where every `[0, 1]`-valued passive
   grammar statistical query changes by at most
   `(2 * G.leafWeight / G.totalWeight) * (4 * G.app * G.leafWeight) ^ (k + 1)`.
2. Meanwhile, `nestedPairProbe n` separates that exact edge in 1 evaluation
   with `8 * n + 5` applications, and for any `2 ^ m` candidate probes with at
   least one accepting `x`, `adaptiveBisect` locates an accepting probe in
   exactly `m` evaluations. -/
theorem passive_sq_barrier_vs_adaptive_bisection {G : GrammarWeights}
    (critical : 4 * G.app * G.leafWeight ≤ 1) (k : Nat) :
    (∃ n ≤ 2 * (Term.depthTerms k).card,
      (∀ (query : Term → Bool → ℝ), (∀ c b, query c b ∈ Set.Icc (0 : ℝ) 1) →
        |G.probeQuery query (nestedPair n) - G.probeQuery query (nestedPair (n + 1))| ≤
          (2 * G.leafWeight / G.totalWeight) * (4 * G.app * G.leafWeight) ^ (k + 1)) ∧
      ¬ lhsAccepts (nestedPairProbe n) (nestedPair n) ∧
      lhsAccepts (nestedPairProbe n) (nestedPair (n + 1)) ∧
      (nestedPairProbe n).appCount = 11 * n + 5) ∧
    (∀ (m : Nat) (ps : Fin (2 ^ m) → Term) (x : Observation.Behavior) (oracle : Term → Bool),
      (∀ c, oracle c = true ↔ lhsAccepts c x) →
      (∃ i : Fin (2 ^ m), lhsAccepts (ps i) x) →
      lhsAccepts (ps (adaptiveBisect m ps oracle).1) x ∧
        (adaptiveBisect m ps oracle).2 = m) := by
  refine ⟨?_, fun m ps x oracle ho hex => adaptiveBisect_correct m ps x oracle ho hex⟩
  obtain ⟨n, hn, _, hdist, _⟩ := G.exists_nestedPair_hard_edge critical k
  refine ⟨n, hn, fun query hq => ?_, ?_, ?_, nestedPairProbe_appCount n⟩
  · calc
      |G.probeQuery query (nestedPair n) - G.probeQuery query (nestedPair (n + 1))|
          ≤ G.behavioralDist (nestedPair n) (nestedPair (n + 1)) :=
            G.abs_probeQuery_sub_le_behavioralDist critical query hq _ _
      _ ≤ G.probeMass (fun c => k + 1 ≤ c.appCount) := hdist
      _ ≤ (2 * G.leafWeight / G.totalWeight) * (4 * G.app * G.leafWeight) ^ (k + 1) :=
            G.probeMass_appCount_tail_le_geometric critical (k + 1)
  · rw [lhsAccepts_nestedPairProbe]; exact Nat.lt_irrefl n
  · rw [lhsAccepts_nestedPairProbe]; exact Nat.lt_succ_self n

end Hstar.Diffusion.GrammarWeights
