module

public import Hstar.Diffusion.Quadratic.ErasingCut
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.Mass

/-!
# Converse entropy, tightness, and escape bounds for erasing exteriors
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

/-- Exterior decoding region relative to a left-erasing family `K`:
every erasing element lies in the interior, and non-erasing applications
with an exterior argument stay exterior and uniquely determine their inputs. -/
structure ErasingExterior {M : Algebra A B X} (K : Erasing M) where
  outside : X → Prop
  not_erasing : ∀ b x, outside x → x ∉ K.erases b
  closed : ∀ b x y, x ∉ K.erases b → (outside x ∨ outside y) → outside (M.op b x y)
  disjoint : ∀ b x y, x ∉ K.erases b → (outside x ∨ outside y) → ∀ a, M.gen a ≠ M.op b x y
  decode : ∀ b x y, x ∉ K.erases b → (outside x ∨ outside y) → ∀ c z w,
    M.op c z w = M.op b x y → c = b ∧ z = x ∧ w = y

namespace ErasingExterior

variable {M : Algebra A B X} {K : Erasing M} (E : ErasingExterior K) (G : Grammar A B)

theorem mass_op (u : Law X) (b : B) (x y : X)
    (hne : x ∉ K.erases b) (h : E.outside x ∨ E.outside y) :
    (step G M u).mass (M.op b x y) =
      G.p * (G.operations.mass b * (u.mass x * u.mass y)) := by
  classical
  have iff' : ∀ c z w, M.op c z w = M.op b x y ↔ c = b ∧ z = x ∧ w = y :=
    fun c z w => ⟨E.decode b x y hne h c z w, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  unfold Law.mass
  rw [expect_step]
  simp only [E.disjoint b x y hne h, ↓reduceIte, Law.expect_const, mul_zero, zero_add, iff']
  exact congrArg (G.p * ·) (convolve_single G u b x y)

open Classical in
def score (u : Law X) (x : X) : ℝ := if E.outside x then -Real.log (u.mass x) else 0

def contribution (u : Law X) : ℝ := u.expect (E.score u)

private theorem log_nonneg (u : Law X) (x : X) : 0 ≤ -Real.log (u.mass x) :=
  neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x))

theorem score_nonneg (u : Law X) (x : X) : 0 ≤ E.score u x := by
  unfold score
  split
  · exact log_nonneg u x
  · exact le_rfl

theorem score_le (u : Law X) (x : X) : E.score u x ≤ -Real.log (u.mass x) := by
  unfold score
  split
  · exact le_rfl
  · exact log_nonneg u x

theorem contribution_le (u : Law X) : E.contribution u ≤ entropy u :=
  u.mono (E.score_le u)

open Classical in
private theorem score_op (u : Law X) (hp : 0 < G.p) (a : X) (ha : E.outside a)
    (b : B) (hb : 0 < G.operations.mass b) (x y : X) (hx : 0 < u.mass x) (hy : 0 < u.mass y) :
    (E.score u x + if x ∈ K.erases b then 0 else E.score u y) +
      (if x = a then -Real.log G.p else 0) ≤
      E.score (step G M u) (M.op b x y) := by
  by_cases hne : x ∈ K.erases b
  · have hxo : ¬ E.outside x := fun ho => E.not_erasing b x ho hne
    have hxa : x ≠ a := by rintro rfl; exact hxo ha
    simpa [score, hne, hxo, hxa] using E.score_nonneg (step G M u) (M.op b x y)
  · simp only [hne, ↓reduceIte]
    by_cases h : E.outside x ∨ E.outside y
    · have he : E.score (step G M u) (M.op b x y) =
          -Real.log ((step G M u).mass (M.op b x y)) := by
        simp [score, E.closed b x y hne h]
      rw [he, E.mass_op G u b x y hne h,
        Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
        Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
      have hlog := Real.log_nonpos hp.le G.valid.2
      split <;> linarith [E.score_le u x, E.score_le u y, log_nonneg G.operations b]
    · have hxa : x ≠ a := by rintro rfl; exact h (Or.inl ha)
      simpa [score, (not_or.mp h).1, (not_or.mp h).2, hxa] using
        E.score_nonneg (step G M u) (M.op b x y)

theorem contribution_step (u : Law X) (hp : 0 < G.p) (a : X) (ha : E.outside a) :
    G.p * ((2 - K.prob G u) * E.contribution u + u.mass a * -Real.log G.p) ≤
      E.contribution (step G M u) := by
  classical
  have expect_mul_right {Y : Type} (v : Law Y) (f : Y → ℝ) (c : ℝ) :
      v.expect (fun y => f y * c) = v.expect f * c := by
    obtain ⟨s, hs⟩ := v.finite_sum
    simp only [hs s (by rfl), Finset.sum_mul, mul_assoc]
  have expect_sub {Y : Type} (v : Law Y) (f g : Y → ℝ) :
      v.expect (fun y => f y - g y) = v.expect f - v.expect g := by
    obtain ⟨s, hs⟩ := v.finite_sum
    rw [hs s (by rfl), hs s (by rfl), hs s (by rfl), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold contribution
  rw [expect_step]
  have h0 : 0 ≤ G.generators.expect (fun c => E.score (step G M u) (M.gen c)) := by
    rw [← G.generators.expect_const 0]
    exact G.generators.mono fun c => E.score_nonneg _ _
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) h0)
    (mul_le_mul_of_nonneg_left ?_ hp.le)
  calc
    _ = G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (E.score u x + if x ∈ K.erases b then 0 else E.score u y) +
          (if x = a then -Real.log G.p else 0)) := by
      have hy : ∀ b : B,
          u.expect (fun x => u.expect fun y =>
            if x ∈ K.erases b then (0 : ℝ) else E.score u y) =
          (1 - u.prob (K.erases b)) * E.contribution u := by
        intro b
        have hi : ∀ x,
            u.expect (fun y => if x ∈ K.erases b then (0 : ℝ) else E.score u y) =
            (1 - if x ∈ K.erases b then (1 : ℝ) else 0) * E.contribution u := by
          intro x
          by_cases hx : x ∈ K.erases b
          · simp [hx, Law.expect_const]
          · simp [hx, contribution]
        simp only [hi, expect_mul_right, expect_sub, Law.expect_const]
        rfl
      have hb : G.operations.expect (fun b => (1 - u.prob (K.erases b)) * E.contribution u) =
          (1 - K.prob G u) * E.contribution u := by
        rw [expect_mul_right, expect_sub, Law.expect_const]
        rfl
      simp only [Law.expect_add, Law.expect_const, Law.expect_single, hy, hb]
      unfold contribution
      ring
    _ ≤ _ := G.operations.mono_pos fun b hb => u.mono_pos fun x hx =>
      u.mono_pos fun y hy => E.score_op G u hp a ha b hb x y hx hy

open Classical in
def info (x : X) : ℝ := if E.outside x then -Real.log (K.lowerMass G x) else 0

theorem info_nonneg (x : X) : 0 ≤ E.info G x := by
  unfold info
  split
  · exact neg_nonneg.mpr (Real.log_nonpos (K.lowerMass_nonneg G x) (K.lowerMass_le_one G x))
  · exact le_rfl

theorem info_le (x : X) : E.info G x ≤ -Real.log (K.lowerMass G x) := by
  unfold info
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (Real.log_nonpos (K.lowerMass_nonneg G x) (K.lowerMass_le_one G x))

theorem limit_op (hl : K.AtomLimit G) (b : B) (x y : X)
    (hne : x ∉ K.erases b) (he : E.outside x ∨ E.outside y) :
    K.lowerMass G (M.op b x y) =
      G.p * (G.operations.mass b * (K.lowerMass G x * K.lowerMass G y)) := by
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (hl (M.op b x y))
  simp only [evolve, E.mass_op G _ b x y hne he] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.mul
    (tendsto_const_nhds.mul ((hl x).mul (hl y))))

private theorem info_op (hl : K.AtomLimit G) (h : Positive G) (hg : Generated M)
    (a : X) (ha : E.outside a) (b : B) (x y : X) (hne : x ∉ K.erases b) :
    E.info G x + E.info G y + atom a x * -Real.log G.p ≤ E.info G (M.op b x y) := by
  have hpos : ∀ z, 0 < K.lowerMass G z := fun z => by
    obtain ⟨k, hk⟩ := hg z
    obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
    exact hc.trans_le (ge_of_tendsto (hl z) ((eventually_ge_atTop k).mono hm))
  have hx := hpos x
  have hy := hpos y
  by_cases he : E.outside x ∨ E.outside y
  · have eq : E.info G (M.op b x y) = -Real.log (K.lowerMass G (M.op b x y)) := by
      simp [info, E.closed b x y hne he]
    rw [eq, E.limit_op G hl b x y hne he,
      Real.log_mul h.binary.ne' (mul_pos (h.op b) (mul_pos hx hy)).ne',
      Real.log_mul (h.op b).ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
    have hb := Real.log_nonpos (h.op b).le (Law.mass_le_one _ _)
    have hp := Real.log_neg h.binary h.nullary
    unfold atom
    split <;> linarith [E.info_le G x, E.info_le G y]
  · have hxa : x ≠ a := by rintro rfl; exact he (Or.inl ha)
    simpa [info, atom, (not_or.mp he).1, (not_or.mp he).2, hxa] using
      E.info_nonneg G (M.op b x y)

private theorem info_step (hl : K.AtomLimit G) (h : Positive G) (hg : Generated M)
    (a : X) (ha : E.outside a) (n : ℕ) :
    G.p * ((2 * K.resolved G n - K.mass G n) * K.cut G n (E.info G) +
      K.resolved G n * K.cut G n (atom a) * -Real.log G.p) ≤
      K.cut G (n + 1) (E.info G) := by
  classical
  have hconst : ∀ c : ℝ, K.cut G n (fun _ => c) = K.resolved G n * c := by
    intro c
    simpa only [one_mul, Erasing.resolved] using K.cut_mul G n (fun _ => 1) c
  rw [Erasing.cut]
  have h0 : 0 ≤ (reset G M).expect (E.info G) := by
    rw [← (reset G M).expect_const 0]
    exact Law.mono _ (E.info_nonneg G)
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) h0)
    (mul_le_mul_of_nonneg_left ?_ h.binary.le)
  have hbound : ∀ b,
      K.resolved G n * K.cut G n (E.info G) +
        (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) *
          K.cut G n (E.info G) +
        K.resolved G n * K.cut G n (atom a) * -Real.log G.p ≤
      K.cut G n (fun x => if x ∈ K.erases b then E.info G (K.target b x)
        else K.cut G n fun y => E.info G (M.op b x y)) := by
    intro b
    have hcomp : K.cut G n (fun x => if x ∈ K.erases b then (0 : ℝ) else 1) =
        K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0) := by
      have h1 : K.cut G n (fun x => if x ∈ K.erases b then (1 : ℝ) else 0) +
          K.cut G n (fun x => if x ∈ K.erases b then (0 : ℝ) else 1) = K.resolved G n := by
        rw [← K.cut_add]
        unfold Erasing.resolved
        congr 1; funext x; by_cases hx : x ∈ K.erases b <;> simp [hx]
      linarith
    calc
      _ = K.cut G n (fun x =>
            (E.info G x * K.resolved G n +
              (if x ∈ K.erases b then (0 : ℝ) else 1) * K.cut G n (E.info G)) +
            atom a x * (-Real.log G.p * K.resolved G n)) := by
        simp only [K.cut_add, K.cut_mul, hcomp]
        ring
      _ ≤ _ := by
        apply K.cut_mono G n
        intro x
        by_cases hx : x ∈ K.erases b
        · have hxo : ¬ E.outside x := fun ho => E.not_erasing b x ho hx
          have hxa : x ≠ a := by rintro rfl; exact hxo ha
          simpa [info, atom, hx, hxo, hxa] using E.info_nonneg G (K.target b x)
        · simp only [hx, ↓reduceIte, one_mul]
          calc
            _ = K.cut G n (fun y => E.info G x + E.info G y + atom a x * -Real.log G.p) := by
              simp only [K.cut_add, hconst]
              ring
            _ ≤ _ := K.cut_mono G n fun y => E.info_op G hl h hg a ha b x y hx
  have hexp : (2 * K.resolved G n - K.mass G n) * K.cut G n (E.info G) +
      K.resolved G n * K.cut G n (atom a) * -Real.log G.p =
      G.operations.expect (fun b =>
        K.resolved G n * K.cut G n (E.info G) +
        (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) *
          K.cut G n (E.info G) +
        K.resolved G n * K.cut G n (atom a) * -Real.log G.p) := by
    obtain ⟨s, hs⟩ := G.operations.finite_sum
    have hm : K.mass G n = ∑ b ∈ s, G.operations.mass b *
        K.cut G n (fun x => if x ∈ K.erases b then 1 else 0) := hs s (by rfl) _
    have h1 : (1 : ℝ) = ∑ b ∈ s, G.operations.mass b := by
      simpa [Law.expect_const] using hs s (by rfl) (fun _ => (1 : ℝ))
    rw [hs s (by rfl)]
    calc
      _ = (∑ b ∈ s, G.operations.mass b) *
            (2 * K.resolved G n * K.cut G n (E.info G) +
              K.resolved G n * K.cut G n (atom a) * -Real.log G.p) -
          (∑ b ∈ s, G.operations.mass b *
            K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) * K.cut G n (E.info G) := by
        rw [← h1, ← hm]
        ring
      _ = ∑ b ∈ s, G.operations.mass b *
            (K.resolved G n * K.cut G n (E.info G) +
              (K.resolved G n - K.cut G n (fun x => if x ∈ K.erases b then 1 else 0)) *
                K.cut G n (E.info G) +
              K.resolved G n * K.cut G n (atom a) * -Real.log G.p) := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
  rw [hexp]
  exact G.operations.mono hbound

/-- At the critical erasing surface `p * (2 - m) = 1`, the limiting distribution has
infinite Shannon entropy. -/
theorem infiniteEntropy (h : Positive G) (hg : Generated M)
    (hp : G.p * (2 - K.limitMass G) = 1) (a : X) (ha : E.outside a) :
    ¬ FiniteEntropy (K.lowerMass G) := by
  intro hf
  have hl := K.atomLimit_of_le G hp.le
  have hpos_a : 0 < K.lowerMass G a := by
    obtain ⟨k, hk⟩ := hg a
    obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
    exact hc.trans_le (ge_of_tendsto (hl a) ((eventually_ge_atTop k).mono hm))
  let J := fun n => K.cut G n (E.info G)
  have hb : BddAbove (Set.range J) := by
    refine ⟨∑' x, K.lowerMass G x * -Real.log (K.lowerMass G x), ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨s, hs⟩ := K.cut_sum G n (E.info G) (E.info_nonneg G)
    apply hs.trans_le
    apply le_trans _ (Summable.sum_le_tsum s
      (fun x _ => mul_nonneg (K.lowerMass_nonneg G x)
        (neg_nonneg.mpr (Real.log_nonpos (K.lowerMass_nonneg G x) (K.lowerMass_le_one G x)))) hf)
    exact Finset.sum_le_sum fun x _ => mul_le_mul (K.cut_le_lowerMass G n x)
      (E.info_le G x) (E.info_nonneg G x) (K.lowerMass_nonneg G x)
  let L := ⨆ n, J n
  have ht : Tendsto J atTop (𝓝 L) :=
    tendsto_atTop_ciSup (K.cut_increasing G (E.info_nonneg G)) hb
  have hr : Tendsto (K.resolved G) atTop (𝓝 1) := by
    simpa [Erasing.retention, hp.le] using K.resolved_tendsto G
  have hm := K.mass_tendsto G
  have he : G.p * ((2 * 1 - K.limitMass G) * L + 1 * K.lowerMass G a * -Real.log G.p) ≤ L :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul ((((tendsto_const_nhds.mul hr).sub hm).mul ht).add
        ((hr.mul (K.cut_tendsto G a)).mul tendsto_const_nhds)))
      ((tendsto_add_atTop_iff_nat 1).mpr ht)
      (Eventually.of_forall (E.info_step G hl h hg a ha))
  have hpos := mul_pos h.binary (mul_pos hpos_a (neg_pos.mpr (Real.log_neg h.binary h.nullary)))
  have hmul : G.p * (2 - K.limitMass G) * L = L := by rw [hp, one_mul]
  linarith

theorem not_boundedEntropy_of_eq (h : Positive G) (hg : Generated M)
    (hp : G.p * (2 - K.limitMass G) = 1) (a : X) (ha : E.outside a) :
    ¬ BoundedEntropy G M :=
  fun hb => E.infiniteEntropy G h hg hp a ha
    (K.finiteEntropy_of_bounded G (K.atomLimit_of_le G hp.le) h hg hb)

theorem not_boundedEntropy_of_gt (h : Positive G)
    (hlim : Tendsto (fun n => K.prob G (evolve G M n)) atTop (𝓝 (K.limitMass G)))
    (hp : 1 < G.p * (2 - K.limitMass G)) {a : X} {k : ℕ} (ha : E.outside a) (hk : Builds M a k) :
    ¬ BoundedEntropy G M := by
  obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
  let δ := (G.p * (2 - K.limitMass G) - 1) / (2 * G.p)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hp) (by linarith [h.binary])
  have hev := hlim.eventually (gt_mem_nhds (show K.limitMass G < K.limitMass G + δ by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let N0 := max k N
  have hge1 : ∀ n ≥ N0, 1 ≤ G.p * (2 - K.prob G (evolve G M n)) := by
    intro n hn
    have h1 := hN n ((le_max_right k N).trans hn)
    have hmul : G.p * δ = (G.p * (2 - K.limitMass G) - 1) / 2 := by
      dsimp only [δ]; field_simp [h.binary.ne']
    have h2 : G.p * (2 - (K.limitMass G + δ)) ≤ G.p * (2 - K.prob G (evolve G M n)) :=
      mul_le_mul_of_nonneg_left (by linarith) h.binary.le
    linarith
  let inc := G.p * (c * -Real.log G.p)
  have hinc : 0 < inc :=
    mul_pos h.binary (mul_pos hc (neg_pos.mpr (Real.log_neg h.binary h.nullary)))
  have hlin : ∀ n : ℕ, (n : ℝ) * inc ≤ E.contribution (evolve G M (N0 + n)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Nat.add_zero]
      unfold contribution
      rw [← (evolve G M N0).expect_const 0]
      exact Law.mono _ (E.score_nonneg _)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc, evolve]
      have hstep := E.contribution_step G (evolve G M (N0 + n)) h.binary a ha
      have hge := hge1 (N0 + n) (Nat.le_add_right N0 n)
      have hcn : 0 ≤ E.contribution (evolve G M (N0 + n)) := by
        unfold contribution
        rw [← (evolve G M (N0 + n)).expect_const 0]
        exact Law.mono _ (E.score_nonneg _)
      have h1 : E.contribution (evolve G M (N0 + n)) ≤
          G.p * (2 - K.prob G (evolve G M (N0 + n))) * E.contribution (evolve G M (N0 + n)) := by
        simpa using mul_le_mul_of_nonneg_right hge hcn
      have hma : c ≤ (evolve G M (N0 + n)).mass a :=
        hm (N0 + n) ((le_max_left k N).trans (Nat.le_add_right N0 n))
      have h2 : inc ≤ G.p * ((evolve G M (N0 + n)).mass a * -Real.log G.p) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hma (neg_nonneg.mpr (Real.log_nonpos h.binary.le G.valid.2)))
          h.binary.le
      linarith
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / inc)
  have h1 := (div_lt_iff₀ hinc).mp hn
  linarith [hlin n, E.contribution_le (evolve G M (N0 + n)), hC (N0 + n)]

private theorem children {r : ℕ}
    (ho : ∀ x, x ∉ ball M r → E.outside x) (b : B) (x y : X)
    (hne : x ∉ K.erases b) (h : M.op b x y ∈ ball M (r + 1)) :
    x ∈ ball M r ∧ y ∈ ball M r := by
  by_contra hn
  have he : E.outside x ∨ E.outside y := by
    by_cases hx : x ∈ ball M r
    · exact Or.inr (ho y fun hy => hn ⟨hx, hy⟩)
    exact Or.inl (ho x hx)
  obtain ⟨n, hn', hbuild⟩ := h
  generalize hz : M.op b x y = z at hbuild
  cases hbuild with
  | gen a => exact E.disjoint b x y hne he a hz.symm
  | @op c z w i j hi hj =>
    obtain ⟨_, rfl, rfl⟩ := E.decode b x y hne he c z w hz.symm
    have := hi.pos M
    have := hj.pos M
    exact hn ⟨⟨i, by omega, hi⟩, ⟨j, by omega, hj⟩⟩

theorem step_upper (u : Law X) {r : ℕ}
    (he : ∀ b x, x ∈ K.erases b → x ∈ ball M r)
    (ho : ∀ x, x ∉ ball M r → E.outside x) :
    (step G M u).prob (ball M (r + 1)) ≤
      1 - G.p + G.p * (K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r)) := by
  classical
  have expect_mul_right {Y : Type} (v : Law Y) (f : Y → ℝ) (c : ℝ) :
      v.expect (fun y => f y * c) = v.expect f * c := by
    obtain ⟨s, hs⟩ := v.finite_sum
    simp only [hs s (by rfl), Finset.sum_mul, mul_assoc]
  have expect_sub {Y : Type} (v : Law Y) (f g : Y → ℝ) :
      v.expect (fun y => f y - g y) = v.expect f - v.expect g := by
    obtain ⟨s, hs⟩ := v.finite_sum
    rw [hs s (by rfl), hs s (by rfl), hs s (by rfl), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  unfold Law.prob
  rw [expect_step]
  have hreset : G.generators.expect (fun a => if M.gen a ∈ ball M (r + 1) then (1 : ℝ) else 0) = 1 := by
    have h : ∀ a, M.gen a ∈ ball M (r + 1) := fun a => ⟨1, by omega, .gen a⟩
    simp [h, Law.expect_const]
  rw [hreset, mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  have hrhs : K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r) =
      G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then 1 else 0) := by
    have hinner : ∀ b,
        u.expect (fun x => u.expect fun y =>
          if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then (1 : ℝ) else 0) =
        u.prob (K.erases b) + (u.prob (ball M r) - u.prob (K.erases b)) * u.prob (ball M r) := by
      intro b
      have hx : ∀ x,
          u.expect (fun y =>
            if x ∈ K.erases b ∨ (x ∈ ball M r ∧ y ∈ ball M r) then (1 : ℝ) else 0) =
          (if x ∈ K.erases b then (1 : ℝ) else 0) +
          ((if x ∈ ball M r then (1 : ℝ) else 0) - (if x ∈ K.erases b then (1 : ℝ) else 0)) *
            u.prob (ball M r) := by
        intro x
        by_cases h1 : x ∈ K.erases b
        · simp [h1, he b x h1, Law.expect_const]
        · by_cases h2 : x ∈ ball M r
          · simp [h1, h2, Law.prob]
          · simp [h1, h2, Law.expect_const]
      simp only [hx, Law.expect_add, expect_mul_right, expect_sub]
      rfl
    simp only [hinner, Law.expect_add, expect_mul_right, expect_sub, Law.expect_const]
    rfl
  change _ ≤ K.prob G u + (u.prob (ball M r) - K.prob G u) * u.prob (ball M r)
  rw [hrhs]
  apply Law.mono; intro b; apply Law.mono; intro x; apply Law.mono; intro y
  split
  · next h =>
    by_cases hne : x ∈ K.erases b
    · simp [hne]
    · simp [E.children ho b x y hne h]
  · split <;> simp

private theorem scalar_upper_erasing {p m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpm : 1 < p * (2 - m))
    (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (hk : ∃ k, f k < 1)
    (hs : ∀ n, f (n + 1) ≤ 1 - p + p * (m + (f n - m) * f n))
    (b : ℝ) (hb : Erasing.retention p m < b) :
    ∀ᶠ n in atTop, f n < b := by
  have hd : ∀ t, Erasing.retention p m < t → t < 1 →
      1 - p + p * (m + (t - m) * t) < t := by
    intro t ht ht1
    simp only [Erasing.retention, hpm.not_ge, ↓reduceIte] at ht
    have hv := (div_lt_iff₀ hp0).mp ht
    nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hv)]
  have hstep : ∀ n, f n < b → f (n + 1) < b := by
    intro n hn
    by_cases h : b < 1
    · have hbm : m ≤ b := by
        have hqm : m ≤ Erasing.retention p m := by
          simp only [Erasing.retention, hpm.not_ge, ↓reduceIte]
          rw [le_div_iff₀ hp0]
          nlinarith
        exact hqm.trans hb.le
      have hmono : m + (f n - m) * f n ≤ m + (b - m) * b := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ b + f n - m by linarith [h0 n])]
      exact (hs n).trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hp0.le)).trans_lt
        (hd b hb h))
    rcases lt_or_eq_of_le (le_of_not_gt h) with h' | rfl
    · exact (h1 _).trans_lt h'
    have hlt1 : f n < 1 := hn
    have hhm : m < 1 := by nlinarith
    have h2 : m + (f n - m) * f n < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hlt1) (show 0 < 1 + f n - m by linarith [h0 n])]
    linarith [hs n, mul_lt_mul_of_pos_left h2 hp0]
  suffices ∃ N, f N < b by
    obtain ⟨N, hN⟩ := this
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Nat.le_induction hN (fun k _ ih => hstep k ih) n hn
  by_contra! h
  have hm_anti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    rcases (h1 n).lt_or_eq with hn | hn
    · exact (hs n).trans (hd _ (hb.trans_le (h n)) hn).le
    · exact (h1 _).trans_eq hn.symm
  let t := ⨅ n, f n
  have ht : Tendsto f atTop (𝓝 t) :=
    tendsto_atTop_ciInf hm_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  obtain ⟨k, hk⟩ := hk
  have hlt : t < 1 := lt_of_le_of_lt (le_of_tendsto ht
    ((eventually_ge_atTop k).mono fun _ hn => hm_anti hn)) hk
  have hbt : b ≤ t := ge_of_tendsto ht (Eventually.of_forall h)
  have he : t ≤ 1 - p + p * (m + (t - m) * t) := le_of_tendsto_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.add ((ht.sub tendsto_const_nhds).mul ht))))
    (Eventually.of_forall hs)
  exact (hd t (hb.trans_le hbt) hlt).not_ge he

theorem atomLimit [Finite A] [Finite B] [Infinite X]
    (h : Positive G) (hg : Generated M)
    (hlim : Tendsto (fun n => K.prob G (evolve G M n)) atTop (𝓝 (K.limitMass G)))
    {R : ℕ} (he : ∀ b x, x ∈ K.erases b → x ∈ ball M R)
    (ho : ∀ x, x ∉ ball M R → E.outside x) :
    K.AtomLimit G := by
  rcases le_or_gt (G.p * (2 - K.limitMass G)) 1 with hp | hp
  · exact K.atomLimit_of_le G hp
  apply K.atomLimit_of_finite_upper G
  intro s b hb
  let q := Erasing.retention G.p (K.limitMass G)
  have hq_eq : q = (1 - G.p + G.p * K.limitMass G) / G.p := by
    simp [q, Erasing.retention, hp.not_ge]
  let δ := min ((b - q) / 2) ((G.p * (2 - K.limitMass G) - 1) / (2 * G.p))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (sub_pos.mpr hp) (by linarith [h.binary]))
  let m' := K.limitMass G + δ
  have hpm' : 1 < G.p * (2 - m') := by
    have hle : δ ≤ (G.p * (2 - K.limitMass G) - 1) / (2 * G.p) := min_le_right _ _
    have hmul : G.p * δ ≤ (G.p * (2 - K.limitMass G) - 1) / 2 := by
      have := mul_le_mul_of_nonneg_left hle h.binary.le
      rwa [show G.p * ((G.p * (2 - K.limitMass G) - 1) / (2 * G.p)) =
        (G.p * (2 - K.limitMass G) - 1) / 2 by field_simp [h.binary.ne']] at this
    dsimp only [m']; linarith
  have hqm' : Erasing.retention G.p m' < b := by
    simp only [Erasing.retention, hpm'.not_ge, ↓reduceIte]
    have h1 : (1 - G.p + G.p * m') / G.p = q + δ := by
      rw [hq_eq]
      dsimp only [m']
      field_simp [h.binary.ne']
      ring
    rw [h1]
    linarith [min_le_left ((b - q) / 2) ((G.p * (2 - K.limitMass G) - 1) / (2 * G.p))]
  have hev := hlim.eventually (gt_mem_nhds (show K.limitMass G < m' by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let r := max R (s.sup (minSize M hg))
  have sub : (s : Set X) ⊆ ball M r := fun x hx =>
    (mem_ball_iff M hg x r).mpr ((Finset.le_sup (f := minSize M hg) hx).trans (le_max_right _ _))
  let f := fun n => (evolve G M (N + n)).prob (ball M r)
  have hk : ∃ k, f k < 1 := by
    obtain ⟨a, ha⟩ := (ball_finite M r).exists_notMem
    obtain ⟨k0, hk0⟩ := hg a
    obtain ⟨c, hc, hm⟩ := mass_eventually G h hk0
    have hu : f k0 + (evolve G M (N + k0)).mass a ≤ 1 := by
      unfold f Law.prob Law.mass
      rw [← Law.expect_add, ← (evolve G M (N + k0)).expect_const 1]
      apply Law.mono; intro x
      by_cases hx : x = a
      · simp [hx, ha]
      · simp only [hx, ↓reduceIte, add_zero]
        split <;> simp
    exact ⟨k0, by linarith [hm (N + k0) (Nat.le_add_left k0 N)]⟩
  have hs : ∀ n, f (n + 1) ≤ 1 - G.p + G.p * (m' + (f n - m') * f n) := by
    intro n
    unfold f
    rw [← Nat.add_assoc, evolve]
    have hup := E.step_upper G (evolve G M (N + n)) (r := r)
      (fun b x hx => by
        obtain ⟨i, hi, hb⟩ := he b x hx
        exact ⟨i, hi.trans (le_max_left _ _), hb⟩)
      (fun x hx => ho x fun hx' => hx (by
        obtain ⟨i, hi, hb⟩ := hx'
        exact ⟨i, hi.trans (le_max_left _ _), hb⟩))
    have hball_sub : (step G M (evolve G M (N + n))).prob (ball M r) ≤
        (step G M (evolve G M (N + n))).prob (ball M (r + 1)) := by
      apply Law.prob_mono
      rintro x ⟨i, hi, hb⟩
      exact ⟨i, by omega, hb⟩
    have hm_le : K.prob G (evolve G M (N + n)) ≤ m' :=
      (hN (N + n) (Nat.le_add_right N n)).le
    have hfn1 : (evolve G M (N + n)).prob (ball M r) ≤ 1 :=
      ((evolve G M (N + n)).prob_bounds _).2
    have hmono : K.prob G (evolve G M (N + n)) * (1 - (evolve G M (N + n)).prob (ball M r)) ≤
        m' * (1 - (evolve G M (N + n)).prob (ball M r)) :=
      mul_le_mul_of_nonneg_right hm_le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hmono h.binary.le]
  have hsc := scalar_upper_erasing h.binary G.valid.2 hpm' f
    (fun n => (Law.prob_bounds _ _).1) (fun n => (Law.prob_bounds _ _).2) hk hs b hqm'
  rw [Filter.eventually_atTop] at hsc ⊢
  obtain ⟨M0, hM0⟩ := hsc
  refine ⟨N + M0, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hn)
  have hj : M0 ≤ j := by omega
  exact (Law.prob_mono _ sub).trans_lt (hM0 j hj)

theorem not_tight [Finite A] [Finite B] [Infinite X]
    (h : Positive G) (hg : Generated M)
    (hlim : Tendsto (fun n => K.prob G (evolve G M n)) atTop (𝓝 (K.limitMass G)))
    (hp : 1 < G.p * (2 - K.limitMass G))
    {R : ℕ} (he : ∀ b x, x ∈ K.erases b → x ∈ ball M R)
    (ho : ∀ x, x ∉ ball M R → E.outside x) : ¬ Tight G M := by
  intro ht
  have hal := E.atomLimit G h hg hlim he ho
  have hq_lt : Erasing.retention G.p (K.limitMass G) < 1 := by
    simp only [Erasing.retention, hp.not_ge, ↓reduceIte]
    exact (div_lt_one h.binary).mpr (by linarith)
  let ε := (1 - Erasing.retention G.p (K.limitMass G)) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨r, hr⟩ := ht ε hε
  have hfin := ball_finite M r
  have hsum_le : ∑ x ∈ hfin.toFinset, K.lowerMass G x ≤ Erasing.retention G.p (K.limitMass G) :=
    (K.lowerMass_hasSum G).summable.sum_le_tsum hfin.toFinset (fun x _ => K.lowerMass_nonneg G x) |>.trans_eq
      (K.lowerMass_hasSum G).tsum_eq
  have hlim_ball : Tendsto (fun n => (evolve G M n).prob (ball M r)) atTop
      (𝓝 (∑ x ∈ hfin.toFinset, K.lowerMass G x)) := by
    have heq : ∀ n, (evolve G M n).prob (ball M r) = ∑ x ∈ hfin.toFinset, (evolve G M n).mass x := by
      intro n
      rw [← Law.prob_finset]
      congr 1
      ext x
      simp
    simp_rw [heq]
    exact tendsto_finsetSum hfin.toFinset fun x _ => hal x
  have hle : 1 - ε ≤ ∑ x ∈ hfin.toFinset, K.lowerMass G x :=
    ge_of_tendsto hlim_ball (Eventually.of_forall hr)
  unfold ε at hle
  linarith

end ErasingExterior

end Hstar.Diffusion.Quadratic
