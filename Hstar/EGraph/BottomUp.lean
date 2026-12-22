module

public import Hstar.Diffusion.FiberEntropy
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Unconditional single-build speedup of bottom-up E-graph construction

Proves that building an extensional E-graph bottom-up by leaf count tests
exponentially fewer candidate applications than raw syntax enumeration—even for
a **single build** with zero multi-query amortization—and does so using only an
`O(1)`-time computable local equivalence filter (`K`-redex avoidance):

1. **Exact raw syntax lower bound (`rawShell_card`, `rawShell_card_lower`):**
   The set `rawShell n` of SKJ `Term`s with `n + 1` leaves has cardinality
   `catalan n * 3^(n + 1) ≥ 3 * 12^n / ((n + 1) * (2 * n + 1))`.
2. **Bottom-up candidate-work bound (`totalBuildWork_le_of_exp`):**
   If level `k` retains at most `N k ≤ C * b^k` classes, forming all binary
   applications `app f x` from earlier levels tests at most
   `C^2 * (L + 1)^2 * b^L` total candidate pairs through level `L`.
3. **Computable `O(1)` local filter (`isKFree`, `toKFree_denote`,
   `kFreeShell_card_le`):**
   Rejecting top-level `K`-redexes `.app (.app .k a) b` (a constant-time check
   when forming `.app f x`) is sound modulo `H*` (`toKFree_denote`,
   `toKFree_leafCount_le`), partitions `K`-free terms into a positive
   three-class grammar with exact rational fixed point `(O, A) = (4/11, 1/2)` at
   `z = 1/11`, and bounds surviving classes at level `n` by
   `(kFreeShell n).card ≤ 11^(n + 1) / 2`.
4. **Unconditional single-build exponential speedup
   (`bottomUp_kFree_single_build_speedup`) and sharpened quotient bound
   (`quotient_card_le_eleven_pow`):**
   Cumulative candidate applications tested by bottom-up `K`-free construction
   through level `L` are at most `(121 / 4) * (L + 1)^2 * 11^L`, beating the
   raw term count at level `L` alone by an exponential factor
   `Ω((12 / 11)^L / L^4)`. As an immediate corollary, the number of distinct
   `H*` behaviors represented at leaf count `n + 1` is at most
   `(11 / 2) * 11^n`, sharpening the proven growth-rate upper bound from
   `23 / 2` to `11`.
-/

@[expose] public section

namespace Hstar.EGraph

open Hstar.Observation (Behavior)
open scoped BigOperators

/-! ### 1. Exact raw SKJ shell count and `12^n` lower bound -/

/-- All raw SKJ terms with exactly `n + 1` leaves. -/
def rawShell : ℕ → Finset Term
  | 0 => {.s, .k, .j}
  | n + 1 =>
    (Finset.antidiagonal n).attach.biUnion fun ⟨⟨i, j⟩, hij⟩ =>
      have : i < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
      have : j < n + 1 := by have := Finset.mem_antidiagonal.mp hij; omega
      (rawShell i ×ˢ rawShell j).image fun p => Term.app p.1 p.2

private theorem rawShell_zero : rawShell 0 = {.s, .k, .j} := by
  rw [rawShell]

private theorem rawShell_succ (n : ℕ) :
    rawShell (n + 1) =
      (Finset.antidiagonal n).biUnion fun p =>
        (rawShell p.1 ×ˢ rawShell p.2).image fun q => Term.app q.1 q.2 := by
  conv_lhs => rw [rawShell]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_antidiagonal, exists_prop]

theorem mem_rawShell_iff (n : ℕ) (t : Term) :
    t ∈ rawShell n ↔ t.leafCount = n + 1 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      rw [rawShell_zero]
      cases t with
      | s | k | j => simp
      | app f x =>
        have hf := f.leafCount_pos
        have hx := x.leafCount_pos
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
          Term.leafCount_app, false_iff]
        omega
    | succ m =>
      rw [rawShell_succ]
      cases t with
      | s | k | j =>
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
          reduceCtorEq, and_false, exists_false, Term.leafCount_s,
          Term.leafCount_k, Term.leafCount_j, false_iff]
        omega
      | app f x =>
        simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
          Finset.mem_product, Prod.exists, Term.app.injEq, Term.leafCount_app]
        constructor
        · rintro ⟨i, j, hij, f', x', ⟨hf', hx'⟩, rfl, rfl⟩
          have hf := (ih i (by omega) f').mp hf'
          have hx := (ih j (by omega) x').mp hx'
          omega
        · intro h
          have hf := f.leafCount_pos
          have hx := x.leafCount_pos
          refine ⟨f.leafCount - 1, x.leafCount - 1, by omega, f, x, ⟨?_, ?_⟩, rfl, rfl⟩
          · exact (ih (f.leafCount - 1) (by omega) f).mpr (by omega)
          · exact (ih (x.leafCount - 1) (by omega) x).mpr (by omega)

/-- Exact count of raw SKJ terms with `n + 1` leaves: `catalan n * 3^(n + 1)`. -/
theorem rawShell_card (n : ℕ) : (rawShell n).card = catalan n * 3 ^ (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [rawShell_zero, catalan_zero]
      decide
    | succ m =>
      rw [rawShell_succ, Finset.card_biUnion]
      · rw [catalan_succ', Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hmem := Finset.mem_antidiagonal.mp hp
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, ih p.1 (by omega), ih p.2 (by omega)]
          have hexp : p.1 + 1 + (p.2 + 1) = m + 1 + 1 := by omega
          calc
            catalan p.1 * 3 ^ (p.1 + 1) * (catalan p.2 * 3 ^ (p.2 + 1))
              = catalan p.1 * catalan p.2 * (3 ^ (p.1 + 1) * 3 ^ (p.2 + 1)) := by ring
            _ = catalan p.1 * catalan p.2 * 3 ^ (m + 1 + 1) := by rw [← pow_add, hexp]
        · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
          simp only [Term.app.injEq] at heq
          exact Prod.ext heq.1 heq.2
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hx1 hx2
        obtain ⟨a₁, b₁, ⟨ha1, hb1⟩, rfl⟩ := hx1
        obtain ⟨a₂, b₂, ⟨ha2, hb2⟩, heq⟩ := hx2
        simp only [Term.app.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have h1 : p₁.1 = p₂.1 := by
          have := (mem_rawShell_iff p₁.1 a₂).mp ha1
          have := (mem_rawShell_iff p₂.1 a₂).mp ha2
          omega
        have h2 : p₁.2 = p₂.2 := by
          have := (mem_rawShell_iff p₁.2 b₂).mp hb1
          have := (mem_rawShell_iff p₂.2 b₂).mp hb2
          omega
        exact hne (Prod.ext h1 h2)

/-- Elementary lower bound on Catalan numbers: `4^n ≤ (n + 1) * (2 * n + 1) * catalan n`. -/
theorem four_pow_le_catalan_mul (n : ℕ) :
    4 ^ n ≤ (n + 1) * (2 * n + 1) * catalan n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hmax : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k ≤
      (2 * n + 1) * (2 * n).choose n := by
    calc
      ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k
        ≤ ∑ _k ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
          refine Finset.sum_le_sum fun k _ => ?_
          simpa using Nat.choose_le_middle k (2 * n)
      _ = (2 * n + 1) * (2 * n).choose n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcat : (n + 1) * catalan n = (2 * n).choose n := by
    have h := catalan_eq_centralBinom_div n
    have hdvd : (n + 1) ∣ (2 * n).choose n := by
      simpa [Nat.centralBinom] using Nat.succ_dvd_centralBinom n
    rw [h, Nat.centralBinom, Nat.mul_div_cancel' hdvd]
  calc
    4 ^ n = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := hsum.symm
    _ ≤ (2 * n + 1) * (2 * n).choose n := hmax
    _ = (2 * n + 1) * ((n + 1) * catalan n) := by rw [hcat]
    _ = (n + 1) * (2 * n + 1) * catalan n := by ring

/-- Explicit `12^n` lower bound on raw SKJ terms at level `n`. -/
theorem rawShell_card_lower (n : ℕ) :
    3 * 12 ^ n ≤ (n + 1) * (2 * n + 1) * (rawShell n).card := by
  rw [rawShell_card]
  have h := Nat.mul_le_mul_right (3 ^ (n + 1)) (four_pow_le_catalan_mul n)
  have h12 : 4 ^ n * 3 ^ (n + 1) = 3 * 12 ^ n := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; ring
  rw [h12] at h
  linarith [show (n + 1) * (2 * n + 1) * catalan n * 3 ^ (n + 1) =
    (n + 1) * (2 * n + 1) * (catalan n * 3 ^ (n + 1)) by ring]

/-! ### 2. Bottom-up E-graph candidate work bound -/

/-- Candidate binary applications formed at level `n + 1` from deduplicated
class counts `N 0, ..., N n`. -/
def buildCandidates (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), N i * N (n - i)

/-- Cumulative candidates generated by bottom-up construction through level `L`:
base leaves `N 0` plus all binary pairs formed at levels `1, ..., L`. -/
def totalBuildWork (N : ℕ → ℕ) (L : ℕ) : ℕ :=
  N 0 + ∑ m ∈ Finset.range L, buildCandidates N m

/-- If each level `k ≤ L` has at most `C * b^k` classes, bottom-up level `n + 1`
tests at most `C^2 * (n + 1) * b^n` candidate pairs. -/
theorem buildCandidates_le_of_exp {N : ℕ → ℕ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    {n : ℕ} (hN : ∀ k ≤ n, (N k : ℝ) ≤ C * b ^ k) :
    (buildCandidates N n : ℝ) ≤ C ^ 2 * ((n + 1 : ℕ) : ℝ) * b ^ n := by
  unfold buildCandidates
  push_cast
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (N i : ℝ) * (N (n - i) : ℝ) ≤ C ^ 2 * b ^ n := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hN i hi_le
    have h2 := hN (n - i) (Nat.sub_le n i)
    have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg hC (pow_nonneg hb _))
    refine hmul.trans_eq ?_
    calc
      C * b ^ i * (C * b ^ (n - i)) = C ^ 2 * (b ^ i * b ^ (n - i)) := by ring
      _ = C ^ 2 * b ^ (i + (n - i)) := by rw [← pow_add]
      _ = C ^ 2 * b ^ n := by rw [Nat.add_sub_of_le hi_le]
  calc
    ∑ i ∈ Finset.range (n + 1), (N i : ℝ) * (N (n - i) : ℝ)
      ≤ ∑ _i ∈ Finset.range (n + 1), C ^ 2 * b ^ n := Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * (C ^ 2 * b ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C ^ 2 * ((n : ℝ) + 1) * b ^ n := by push_cast; ring

/-- Cumulative bottom-up candidate work through level `L` is at most
`N 0 + C^2 * L^2 * b^L` whenever `1 ≤ b` and `N k ≤ C * b^k` for `k ≤ L`. -/
theorem totalBuildWork_le_of_exp {N : ℕ → ℕ} {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b)
    {L : ℕ} (hN : ∀ k ≤ L, (N k : ℝ) ≤ C * b ^ k) :
    (totalBuildWork N L : ℝ) ≤ (N 0 : ℝ) + C ^ 2 * (L : ℝ) ^ 2 * b ^ L := by
  unfold totalBuildWork
  push_cast
  have hb0 : 0 ≤ b := by linarith
  have hsum :
      ∑ m ∈ Finset.range L, (buildCandidates N m : ℝ) ≤ C ^ 2 * (L : ℝ) ^ 2 * b ^ L := by
    have hterm : ∀ m ∈ Finset.range L,
        (buildCandidates N m : ℝ) ≤ C ^ 2 * (L : ℝ) * b ^ L := by
      intro m hm
      have hm_lt : m < L := Finset.mem_range.mp hm
      have h1 := buildCandidates_le_of_exp hC hb0 (n := m) (fun k hk => hN k (by omega))
      have hmL : ((m + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm_lt
      have hpow : b ^ m ≤ b ^ L := pow_le_pow_right₀ hb hm_lt.le
      calc
        (buildCandidates N m : ℝ) ≤ C ^ 2 * ((m + 1 : ℕ) : ℝ) * b ^ m := h1
        _ ≤ C ^ 2 * (L : ℝ) * b ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmL (sq_nonneg C)) (pow_nonneg hb0 _)
        _ ≤ C ^ 2 * (L : ℝ) * b ^ L :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg C) (Nat.cast_nonneg L))
    calc
      ∑ m ∈ Finset.range L, (buildCandidates N m : ℝ)
        ≤ ∑ _m ∈ Finset.range L, C ^ 2 * (L : ℝ) * b ^ L := Finset.sum_le_sum hterm
      _ = (L : ℝ) * (C ^ 2 * (L : ℝ) * b ^ L) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = C ^ 2 * (L : ℝ) ^ 2 * b ^ L := by ring
  linarith

/-! ### 3. Computable `O(1)` local `K`-redex filter and exact `11^n` bound -/

/-- Whether a term has the shape `.app .k t` (so applying it to any argument
forms a `K`-redex). Checking this on a candidate application `.app f x` takes
`O(1)` time. -/
def isKApp : Term → Bool
  | .app .k _ => true
  | _ => false

/-- Hereditary `K`-redex freedom: no subterm has the shape `.app (.app .k a) b`. -/
def isKFree : Term → Bool
  | .s | .k | .j => true
  | .app f x => !isKApp f && isKFree f && isKFree x

/-- Sound reduction to a `K`-free representative of equal or smaller leaf count. -/
def toKFree : Term → Term
  | .s => .s
  | .k => .k
  | .j => .j
  | .app f x =>
    let f' := toKFree f
    let x' := toKFree x
    match f' with
    | .app .k a => a
    | _ => .app f' x'

theorem toKFree_isKFree (t : Term) : isKFree (toKFree t) = true := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    simp only [toKFree]
    cases hf : toKFree f with
    | s | k | j => simp [isKFree, isKApp, ihx]
    | app u v =>
      cases u with
      | k =>
        rw [hf] at ihf
        simp only [isKFree, Bool.and_eq_true] at ihf
        exact ihf.2
      | s | j | app _ _ =>
        rw [hf] at ihf
        dsimp only
        rw [isKFree]
        simp only [isKApp, Bool.not_false, Bool.true_and, ihf, ihx]

theorem toKFree_denote (t : Term) :
    (Algebra.denote (toKFree t) : Behavior) = Algebra.denote t := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    simp only [toKFree]
    cases hf : toKFree f with
    | s | k | j =>
      change CombinatoryAlgebra.app (Algebra.denote _) (Algebra.denote (toKFree x)) =
        CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
      rw [← hf, ihf, ihx]
    | app u v =>
      cases u with
      | k =>
        change (Algebra.denote v : Behavior) =
          CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
        rw [← ihf, hf]
        change (Algebra.denote v : Behavior) =
          CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.k : Behavior) (Algebra.denote v))
            (Algebra.denote x)
        exact (CombinatoryAlgebra.app_k _ _).symm
      | s | j | app _ _ =>
        change CombinatoryAlgebra.app (Algebra.denote _) (Algebra.denote (toKFree x)) =
          CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
        rw [← hf, ihf, ihx]

theorem toKFree_leafCount_le (t : Term) : (toKFree t).leafCount ≤ t.leafCount := by
  induction t with
  | s | k | j => exact le_rfl
  | app f x ihf ihx =>
    simp only [toKFree, Term.leafCount_app]
    cases hf : toKFree f with
    | s | k | j =>
      rw [hf] at ihf
      simp only [Term.leafCount_app]
      omega
    | app u v =>
      cases u with
      | k =>
        rw [hf, Term.leafCount_app, Term.leafCount_k] at ihf
        dsimp only
        omega
      | s | j | app _ _ =>
        rw [hf] at ihf
        dsimp only
        rw [Term.leafCount_app]
        omega

/-- `K`-free SKJ terms with `n + 1` leaves. -/
def kFreeShell (n : ℕ) : Finset Term :=
  (rawShell n).filter fun t => isKFree t = true

/-- `K`-free SKJ terms with `n + 1` leaves that are neither `.k` nor `.app .k t`
(the "other" class `O` in the positive three-class grammar). -/
def kFreeOther (n : ℕ) : Finset Term :=
  (kFreeShell n).filter fun t => t ≠ .k ∧ isKApp t = false

private theorem kFreeShell_card_zero : (kFreeShell 0).card = 3 := by
  rw [kFreeShell, rawShell_zero]
  decide

private theorem kFreeOther_card_zero : (kFreeOther 0).card = 2 := by
  rw [kFreeOther, kFreeShell, rawShell_zero]
  decide

private theorem kFreeOther_card_succ (n : ℕ) :
    (kFreeOther (n + 1)).card =
      ∑ p ∈ Finset.antidiagonal n, (kFreeOther p.1).card * (kFreeShell p.2).card := by
  have heq :
      kFreeOther (n + 1) =
        (Finset.antidiagonal n).biUnion fun p =>
          (kFreeOther p.1 ×ˢ kFreeShell p.2).image fun q => Term.app q.1 q.2 := by
    ext t
    simp only [kFreeOther, kFreeShell, Finset.mem_filter, mem_rawShell_iff,
      Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    cases t with
    | s | k | j =>
      simp only [Term.leafCount_s, Term.leafCount_k, Term.leafCount_j, reduceCtorEq,
        and_false, exists_false, iff_false]
      omega
    | app f x =>
      simp only [Term.leafCount_app, isKFree, Bool.and_eq_true, Bool.not_eq_true',
        Term.app.injEq]
      constructor
      · rintro ⟨⟨hleaf, ⟨hfapp, hff⟩, hxf⟩, _, hfnotk⟩
        have hfk : f ≠ .k := by
          intro h; subst h; simp [isKApp] at hfnotk
        have hfpos := f.leafCount_pos
        have hxpos := x.leafCount_pos
        exact ⟨f.leafCount - 1, x.leafCount - 1, by omega, f, x,
          ⟨⟨⟨by omega, hff⟩, hfk, hfapp⟩, ⟨by omega, hxf⟩⟩, rfl, rfl⟩
      · rintro ⟨i, j, hij, f', x', ⟨⟨⟨hfi, hff⟩, hfk, hfapp⟩, ⟨hxj, hxf⟩⟩, rfl, rfl⟩
        refine ⟨⟨by omega, ⟨hfapp, hff⟩, hxf⟩, by simp, ?_⟩
        cases f' with
        | k => exact (hfk rfl).elim
        | s | j | app _ _ => rfl
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_image_of_injective]
    · exact Finset.card_product _ _
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Term.app.injEq] at h
      exact Prod.ext h.1 h.2
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hx1 hx2
    obtain ⟨a₁, b₁, ⟨ha1, hb1⟩, rfl⟩ := hx1
    obtain ⟨a₂, b₂, ⟨ha2, hb2⟩, h⟩ := hx2
    simp only [Term.app.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have ha1' := (mem_rawShell_iff p₁.1 a₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
    have ha2' := (mem_rawShell_iff p₂.1 a₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1
    have hb1' := (mem_rawShell_iff p₁.2 b₂).mp (Finset.mem_filter.mp hb1).1
    have hb2' := (mem_rawShell_iff p₂.2 b₂).mp (Finset.mem_filter.mp hb2).1
    exact hne (Prod.ext (by omega) (by omega))

private theorem kFreeShell_card_succ (n : ℕ) :
    (kFreeShell (n + 1)).card = (kFreeShell n).card + (kFreeOther (n + 1)).card := by
  have hpart :
      kFreeShell (n + 1) =
        ((kFreeShell n).image (Term.app .k)) ∪ kFreeOther (n + 1) := by
    ext t
    simp only [kFreeOther, kFreeShell, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      mem_rawShell_iff]
    cases t with
    | s | k | j =>
      simp only [Term.leafCount_s, Term.leafCount_k, Term.leafCount_j, reduceCtorEq,
        and_false, exists_false, false_or]
      omega
    | app f x =>
      cases f with
      | k =>
        simp only [Term.leafCount_app, Term.leafCount_k, isKFree, isKApp, Bool.not_false,
          Bool.true_and, Term.app.injEq, true_and, exists_eq_right,
          Bool.true_eq_false, and_false, or_false]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      | s | j | app _ _ =>
        simp only [Term.app.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or,
          isKApp, ne_eq, not_false_eq_true, and_self, and_true]
  have hdisj : Disjoint ((kFreeShell n).image (Term.app .k)) (kFreeOther (n + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨x, _, rfl⟩
    have hnot := (Finset.mem_filter.mp ht2).2.2
    simp [isKApp] at hnot
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
  intro a b h
  simp only [Term.app.injEq, true_and] at h
  exact h

/-- Positive generating-function fixed-point bound at `z = 1/11`:
`∑_{k=0}^N (kFreeOther k).card * (1/11)^(k+1) ≤ 4/11` and
`∑_{k=0}^N (kFreeShell k).card * (1/11)^(k+1) ≤ 1/2`. -/
theorem kFree_weighted_sum_le (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), ((kFreeOther k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1)) ≤ 4 / 11 ∧
    (∑ k ∈ Finset.range (N + 1), ((kFreeShell k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1)) ≤ 1 / 2 := by
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
      kFreeOther_card_zero, kFreeShell_card_zero]
    norm_num
  | succ N ih =>
    have hO_sum :
        (∑ k ∈ Finset.range (N + 1 + 1), ((kFreeOther k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1)) ≤
          4 / 11 := by
      have hsplit :
          ∑ k ∈ Finset.range (N + 2), ((kFreeOther k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1) =
            (2 : ℝ) * (1 / 11 : ℝ) +
            ∑ m ∈ Finset.range (N + 1),
              ((kFreeOther (m + 1)).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2) := by
        rw [Finset.sum_range_succ', kFreeOther_card_zero]
        simp only [zero_add, pow_one, Nat.cast_ofNat]
        ring
      rw [hsplit]
      have hprod :
          (∑ m ∈ Finset.range (N + 1),
              ((kFreeOther (m + 1)).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2)) ≤
            (∑ i ∈ Finset.range (N + 1), ((kFreeOther i).card : ℝ) * (1 / 11 : ℝ) ^ (i + 1)) *
            (∑ j ∈ Finset.range (N + 1), ((kFreeShell j).card : ℝ) * (1 / 11 : ℝ) ^ (j + 1)) := by
        have hrew :
            ∑ m ∈ Finset.range (N + 1),
              ((kFreeOther (m + 1)).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2) =
            ∑ m ∈ Finset.range (N + 1),
              ∑ p ∈ Finset.antidiagonal m,
                (((kFreeOther p.1).card : ℝ) * (1 / 11 : ℝ) ^ (p.1 + 1)) *
                (((kFreeShell p.2).card : ℝ) * (1 / 11 : ℝ) ^ (p.2 + 1)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [kFreeOther_card_succ]
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpm := Finset.mem_antidiagonal.mp hp
          have hexp : p.1 + 1 + (p.2 + 1) = m + 2 := by omega
          calc
            ((kFreeOther p.1).card : ℝ) * ((kFreeShell p.2).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2)
              = ((kFreeOther p.1).card : ℝ) * ((kFreeShell p.2).card : ℝ) *
                  ((1 / 11 : ℝ) ^ (p.1 + 1) * (1 / 11 : ℝ) ^ (p.2 + 1)) := by
                rw [← pow_add, hexp]
            _ = (((kFreeOther p.1).card : ℝ) * (1 / 11 : ℝ) ^ (p.1 + 1)) *
                (((kFreeShell p.2).card : ℝ) * (1 / 11 : ℝ) ^ (p.2 + 1)) := by ring
        rw [hrew, Finset.sum_mul_sum, ← Finset.sum_product']
        have htri :
            ∑ m ∈ Finset.range (N + 1),
              ∑ p ∈ Finset.antidiagonal m,
                (((kFreeOther p.1).card : ℝ) * (1 / 11 : ℝ) ^ (p.1 + 1)) *
                (((kFreeShell p.2).card : ℝ) * (1 / 11 : ℝ) ^ (p.2 + 1)) =
            ∑ p ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal,
              (((kFreeOther p.1).card : ℝ) * (1 / 11 : ℝ) ^ (p.1 + 1)) *
              (((kFreeShell p.2).card : ℝ) * (1 / 11 : ℝ) ^ (p.2 + 1)) := by
          rw [Finset.sum_biUnion]
          intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := Finset.mem_antidiagonal.mp hp1
          have h2 := Finset.mem_antidiagonal.mp hp2
          exact hne (by omega)
        rw [htri]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal] at hp
        rcases hp with ⟨m, hm, hpm⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hmul :
          (∑ i ∈ Finset.range (N + 1), ((kFreeOther i).card : ℝ) * (1 / 11 : ℝ) ^ (i + 1)) *
          (∑ j ∈ Finset.range (N + 1), ((kFreeShell j).card : ℝ) * (1 / 11 : ℝ) ^ (j + 1)) ≤
            (4 / 11 : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul ih.1 ih.2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      linarith
    refine ⟨hO_sum, ?_⟩
    have hA_split :
        ∑ k ∈ Finset.range (N + 2), ((kFreeShell k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1) =
          (1 / 11 : ℝ) +
          (1 / 11 : ℝ) *
            (∑ m ∈ Finset.range (N + 1), ((kFreeShell m).card : ℝ) * (1 / 11 : ℝ) ^ (m + 1)) +
          (∑ k ∈ Finset.range (N + 2), ((kFreeOther k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1)) := by
      rw [Finset.sum_range_succ' (f := fun k => ((kFreeShell k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1)),
        Finset.sum_range_succ' (f := fun k => ((kFreeOther k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1))]
      simp only [kFreeShell_card_zero, kFreeOther_card_zero, zero_add, pow_one, Nat.cast_ofNat]
      have hbody :
          ∑ m ∈ Finset.range (N + 1), ((kFreeShell (m + 1)).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2) =
            (1 / 11 : ℝ) *
              (∑ m ∈ Finset.range (N + 1), ((kFreeShell m).card : ℝ) * (1 / 11 : ℝ) ^ (m + 1)) +
            ∑ m ∈ Finset.range (N + 1),
              ((kFreeOther (m + 1)).card : ℝ) * (1 / 11 : ℝ) ^ (m + 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [kFreeShell_card_succ]
        push_cast
        rw [pow_succ']
        ring
      rw [hbody]
      ring
    rw [hA_split]
    linarith [ih.2]

/-- Exact unconditional upper bound on `K`-free SKJ terms of leaf count `n + 1`:
`(kFreeShell n).card ≤ (11 / 2) * 11^n`. -/
theorem kFreeShell_card_le (n : ℕ) :
    ((kFreeShell n).card : ℝ) ≤ (11 / 2 : ℝ) * (11 : ℝ) ^ n := by
  have hsum := (kFree_weighted_sum_le n).2
  have hterm :
      ((kFreeShell n).card : ℝ) * (1 / 11 : ℝ) ^ (n + 1) ≤
        ∑ k ∈ Finset.range (n + 1), ((kFreeShell k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1) :=
    Finset.single_le_sum (f := fun k => ((kFreeShell k).card : ℝ) * (1 / 11 : ℝ) ^ (k + 1))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : ((kFreeShell n).card : ℝ) * (1 / 11 : ℝ) ^ (n + 1) ≤ 1 / 2 := hterm.trans hsum
  have hpow : (0 : ℝ) < (11 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hle hpow.le
  have hcancel : (1 / 11 : ℝ) ^ (n + 1) * (11 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [mul_assoc, hcancel, mul_one, pow_succ'] at hmul
  linarith

/-! ### 4. Unconditional single-build speedup and sharpened quotient bound -/

/-- **Unconditional single-build exponential speedup:** Bottom-up E-graph
construction using only the `O(1)`-time local `K`-redex filter (`isKFree`)
tests at most `3 + (121 / 4) * L^2 * 11^L` cumulative candidate pairs through
level `L`, compared to at least `3 * 12^L / ((L + 1) * (2 * L + 1))` raw SKJ
terms at level `L` alone—giving a strict single-build exponential speedup
`Ω((12 / 11)^L / L^4)` with zero amortization and zero oracle calls. -/
theorem bottomUp_kFree_single_build_speedup (L : ℕ) :
    (totalBuildWork (fun k => (kFreeShell k).card) L : ℝ) ≤
      3 + (121 / 4 : ℝ) * (L : ℝ) ^ 2 * (11 : ℝ) ^ L ∧
    3 * (12 : ℝ) ^ L ≤
      ((L + 1 : ℕ) : ℝ) * ((2 * L + 1 : ℕ) : ℝ) * ((rawShell L).card : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := totalBuildWork_le_of_exp (N := fun k => (kFreeShell k).card)
      (C := 11 / 2) (b := 11) (by norm_num) (by norm_num) (L := L)
      (fun k _ => kFreeShell_card_le k)
    rw [kFreeShell_card_zero] at h
    norm_num at h ⊢
    linarith
  · exact_mod_cast rawShell_card_lower L

open Classical in
/-- **Sharpened quotient growth bound (`11 < 23/2 < 12`):** Every `H*` behavior
represented by a term of leaf count `≤ n + 1` is already represented by a
`K`-free term of leaf count `≤ n + 1`, so the number of distinct represented
behaviors at minimal leaf count `n + 1` is at most `(11 / 2) * 11^n`
(improving the proven quotient base from `23 / 2` to `11`). -/
theorem quotient_shell_card_le_eleven_pow (n : ℕ) :
    (((rawShell n).image (fun t => (Algebra.denote t : Behavior))).filter
      fun c => ∀ m < n, c ∉ (rawShell m).image (fun t => (Algebra.denote t : Behavior))).card ≤
      (kFreeShell n).card := by
  let Q := ((rawShell n).image (fun t => (Algebra.denote t : Behavior))).filter
    fun c => ∀ m < n, c ∉ (rawShell m).image (fun t => (Algebra.denote t : Behavior))
  have hsub : Q ⊆ (kFreeShell n).image (fun t => (Algebra.denote t : Behavior)) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_img, hc_min⟩
    rcases Finset.mem_image.mp hc_img with ⟨t, ht_raw, rfl⟩
    have hlt := toKFree_leafCount_le t
    have hleaf_t := (mem_rawShell_iff n t).mp ht_raw
    have hleaf_pos := (toKFree t).leafCount_pos
    have heq_leaf : (toKFree t).leafCount = n + 1 := by
      by_contra hne
      have hlt' : (toKFree t).leafCount - 1 < n := by omega
      have hmem : toKFree t ∈ rawShell ((toKFree t).leafCount - 1) :=
        (mem_rawShell_iff _ _).mpr (by omega)
      exact hc_min _ hlt' (Finset.mem_image.mpr ⟨toKFree t, hmem, toKFree_denote t⟩)
    have ht_kfree : toKFree t ∈ kFreeShell n :=
      Finset.mem_filter.mpr ⟨(mem_rawShell_iff n _).mpr heq_leaf, toKFree_isKFree t⟩
    exact Finset.mem_image.mpr ⟨toKFree t, ht_kfree, toKFree_denote t⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

open Classical in
theorem quotient_shell_card_le_real (n : ℕ) :
    ((((rawShell n).image (fun t => (Algebra.denote t : Behavior))).filter
      fun c => ∀ m < n, c ∉ (rawShell m).image (fun t => (Algebra.denote t : Behavior))).card : ℝ) ≤
      (11 / 2 : ℝ) * (11 : ℝ) ^ n :=
  (Nat.cast_le.mpr (quotient_shell_card_le_eleven_pow n)).trans (kFreeShell_card_le n)

end Hstar.EGraph
