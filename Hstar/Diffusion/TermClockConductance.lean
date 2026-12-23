module

public import Hstar.Diffusion.PCFGClock
public import Hstar.Diffusion.FiberEntropy
import Hstar.Diffusion.BehavioralDepth

/-!
# Term-clock conductance, leaf sensitivity, and critical-point collapse

This module investigates Conjecture C2 from `doc/fiber-entropy-conjectures.md`,
connecting the singleton normalized term-clock exit conductance of a represented
`H*`-class `c` to leaf sensitivity and proving that the global term-clock
spectral gap collapses to zero at criticality `4 * G.app * G.leafWeight = 1`.

Main results:
1. **Exact leaf-sensitivity identity:** For every represented class `c`, the
   singleton normalized term-clock exit conductance `G.singletonExitConductance c`
   equals the conditional fiber expectation of `exitEditCount t / (2 * leafCount t)`
   up to the leaf-weight ratio `ρ_G = min(G.s, G.k, G.j) / max(G.s, G.k, G.j)`
   (with exact equality when `G.s = G.k = G.j`), and is sandwiched within a factor
   of `2 / ρ_G` of `E_c[sensitiveLeafCount t / leafCount t]`.
2. **Minimal-representative sensitivity structure:**
   - **Head-application sensitivity:** In any minimal-leafCount (or maximal-weight,
     for `4 * G.app * G.leafWeight ≤ 1`) representative `t`, every leaf at the head
     of an arity-≥2 application `Term.app (Term.app l x) y` is sensitive (replacing
     `l` with `.k` strictly shrinks the term), and `t` contains no `K`-redexes.
   - **Right-leaning spine sensitivity:** In any minimal-leafCount right-leaning
     spine, every leaf is sensitive (`sensitiveLeafCount t = t.leafCount`).
3. **Finite critical alive-leaf moment:** Counting only leaves outside dead
   `K`-arguments (`Term.aliveLeafCount`), the weighted sum
   `∑' t, G.weight t * aliveLeafCount t` equals
   `G.leafWeight / (1 - 2 * G.app * G.totalWeight + G.delta)` throughout
   `4 * G.app * G.leafWeight ≤ 1` — in particular, it equals `G.leafWeight / G.delta`
   and remains finite even at criticality `4 * G.app * G.leafWeight = 1`, where
   `∑' t, G.weight t * leafCount t` diverges. Consequently, total off-diagonal
   per-leaf-clock quotient flow is finite even at criticality.
4. **Critical-point term-clock collapse (`4 * G.app * G.leafWeight = 1`):**
   Via an exact bijection `Term.rightCoreEquiv` decomposing every raw term `t`
   into a same-behavior right-core `r` and `r.leafCount` independent `K`-wrapper
   lists, we prove uniform collapse on high-complexity classes:
   for every `ε > 0`, there is `M : ℕ` such that every represented class `c`
   with minimum leaf count `≥ M` has `G.singletonExitConductance c < ε`.
   Hence `⨅ c : RepresentedBehavior, ENNReal.ofReal (G.singletonExitConductance c.1) = 0`
   and `G.contextualGap .perTerm = 0` at criticality, in sharp contrast to the
   uniformly positive per-leaf-clock gap (`GrammarWeights.perLeaf_gap_lower`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

namespace Hstar.Term

/-! ### 1. Exit edits, sensitive leaves, and `K`-alive leaves -/

/-- Single-leaf neighbors of `t` that change its contextual behavior. -/
noncomputable def exitNeighbors (t : Term) : Finset Term :=
  open Classical in
  t.leafNeighbors.filter fun u =>
    (Algebra.denote u : Observation.Behavior) ≠ Algebra.denote t

/-- Number of single-leaf edits of `t` that exit its behavioral fiber. -/
noncomputable def exitEditCount (t : Term) : ℕ := t.exitNeighbors.card

theorem exitEditCount_le_leafChoices (t : Term) : t.exitEditCount ≤ t.leafChoices := by
  classical
  unfold exitEditCount exitNeighbors
  exact (Finset.card_filter_le _ _).trans_eq t.card_leafNeighbors

/-- Number of sensitive leaf positions of `sub` when placed inside context `ctx`:
a leaf position is sensitive if at least one of its two single-leaf edits changes
the contextual behavior of `ctx sub`. -/
noncomputable def sensitiveLeafCountIn (ctx : Term → Term) : Term → ℕ
  | .s =>
    open Classical in
    if ∃ l ∈ Term.s.leafNeighbors,
      (Algebra.denote (ctx l) : Observation.Behavior) ≠ Algebra.denote (ctx .s) then 1 else 0
  | .k =>
    open Classical in
    if ∃ l ∈ Term.k.leafNeighbors,
      (Algebra.denote (ctx l) : Observation.Behavior) ≠ Algebra.denote (ctx .k) then 1 else 0
  | .j =>
    open Classical in
    if ∃ l ∈ Term.j.leafNeighbors,
      (Algebra.denote (ctx l) : Observation.Behavior) ≠ Algebra.denote (ctx .j) then 1 else 0
  | .app f x =>
    sensitiveLeafCountIn (fun g => ctx (.app g x)) f +
      sensitiveLeafCountIn (fun y => ctx (.app f y)) x

/-- Number of sensitive leaf positions in a closed term `t`. -/
noncomputable def sensitiveLeafCount (t : Term) : ℕ := t.sensitiveLeafCountIn id

/-- Number of leaves of `t` that do not lie inside the discarded argument `y`
of any syntactic `K`-redex `Term.app (Term.app .k x) y`. -/
def aliveLeafCount : Term → ℕ
  | .s | .k | .j => 1
  | .app (.app .k x) _ => 1 + aliveLeafCount x
  | .app f x => aliveLeafCount f + aliveLeafCount x

@[simp] theorem aliveLeafCount_s : Term.s.aliveLeafCount = 1 := rfl
@[simp] theorem aliveLeafCount_k : Term.k.aliveLeafCount = 1 := rfl
@[simp] theorem aliveLeafCount_j : Term.j.aliveLeafCount = 1 := rfl

theorem aliveLeafCount_app_k_app (x y : Term) :
    (Term.app (.app .k x) y).aliveLeafCount = 1 + x.aliveLeafCount := rfl

theorem aliveLeafCount_app_le (f x : Term) :
    (Term.app f x).aliveLeafCount ≤ f.aliveLeafCount + x.aliveLeafCount := by
  cases f with
  | s | k | j => exact le_rfl
  | app f1 f2 =>
    cases f1 with
    | k =>
      change 1 + f2.aliveLeafCount ≤ (1 + f2.aliveLeafCount) + x.aliveLeafCount
      omega
    | s | j | app _ _ => exact le_rfl

theorem aliveLeafCount_le_leafCount (t : Term) : t.aliveLeafCount ≤ t.leafCount := by
  induction t with
  | s | k | j => exact le_rfl
  | app f x ihf ihx =>
    calc
      (Term.app f x).aliveLeafCount ≤ f.aliveLeafCount + x.aliveLeafCount := aliveLeafCount_app_le f x
      _ ≤ f.leafCount + x.leafCount := Nat.add_le_add ihf ihx
      _ = (Term.app f x).leafCount := (leafCount_app f x).symm

theorem aliveLeafCount_pos (t : Term) : 0 < t.aliveLeafCount := by
  cases t with
  | s | k | j => exact Nat.one_pos
  | app f x =>
    cases f with
    | k => simp [aliveLeafCount]
    | s | j => simp [aliveLeafCount]
    | app f1 f2 =>
      cases f1 with
      | k => change 0 < 1 + f2.aliveLeafCount; omega
      | s | j | app _ _ =>
        change 0 < (Term.app _ f2).aliveLeafCount + x.aliveLeafCount
        exact Nat.add_pos_right _ (aliveLeafCount_pos x)

private theorem sensitiveLeafCountIn_le_leafCount (ctx : Term → Term) (t : Term) :
    t.sensitiveLeafCountIn ctx ≤ t.leafCount := by
  induction t generalizing ctx with
  | s | k | j =>
    unfold sensitiveLeafCountIn
    split <;> simp [leafCount]
  | app f x ihf ihx =>
    simp only [sensitiveLeafCountIn, leafCount_app]
    exact Nat.add_le_add (ihf _) (ihx _)

theorem sensitiveLeafCount_le_leafCount (t : Term) : t.sensitiveLeafCount ≤ t.leafCount :=
  sensitiveLeafCountIn_le_leafCount id t

open Classical in
private theorem exitCountIn_bounds (ctx : Term → Term) (t : Term)
    (hinj : ∀ u v, u ∈ t.leafNeighbors → v ∈ t.leafNeighbors → ctx u = ctx v → u = v) :
    let exited := (t.leafNeighbors.filter fun u =>
      (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx t)).card
    t.sensitiveLeafCountIn ctx ≤ exited ∧ exited ≤ 2 * t.sensitiveLeafCountIn ctx := by
  induction t generalizing ctx with
  | s | k | j =>
    have hleaf (x : Term) (hx : x.leafNeighbors.card = 2)
        (hdef : x.sensitiveLeafCountIn ctx =
          if ∃ l ∈ x.leafNeighbors,
            (Algebra.denote (ctx l) : Observation.Behavior) ≠ Algebra.denote (ctx x) then 1 else 0) :
        x.sensitiveLeafCountIn ctx ≤ (x.leafNeighbors.filter fun u =>
          (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx x)).card ∧
        (x.leafNeighbors.filter fun u =>
          (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx x)).card ≤
            2 * x.sensitiveLeafCountIn ctx := by
      rw [hdef]
      split_ifs with h
      · obtain ⟨l, hl, hne⟩ := h
        constructor
        · exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hne⟩⟩
        · have hcard := (Finset.card_filter_le x.leafNeighbors fun u =>
            (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx x)).trans_eq hx
          omega
      · have hempty : (x.leafNeighbors.filter fun u =>
            (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx x)) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
          intro hu
          by_contra hne
          exact h ⟨u, hu, hne⟩
        simp [hempty]
    exact hleaf _ (by decide) rfl
  | app f x ihf ihx =>
    have hdisj : Disjoint (f.leafNeighbors.image fun g => Term.app g x)
        (x.leafNeighbors.image (Term.app f)) := by
      refine Finset.disjoint_left.mpr fun t ht htx => ?_
      obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp ht
      obtain ⟨y, _, hfy⟩ := Finset.mem_image.mp htx
      exact (mem_leafNeighbors.mp hg).ne (Term.app.inj (hgx.trans hfy.symm)).1.symm
    have hsplit :
        ((Term.app f x).leafNeighbors.filter fun u =>
          (Algebra.denote (ctx u) : Observation.Behavior) ≠ Algebra.denote (ctx (.app f x))).card =
        (f.leafNeighbors.filter fun g =>
          (Algebra.denote (ctx (.app g x)) : Observation.Behavior) ≠ Algebra.denote (ctx (.app f x))).card +
        (x.leafNeighbors.filter fun y =>
          (Algebra.denote (ctx (.app f y)) : Observation.Behavior) ≠ Algebra.denote (ctx (.app f x))).card := by
      rw [leafNeighbors, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      · rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => (Term.app.inj h).1)]
      · rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => (Term.app.inj h).2)]
    have hf := ihf (fun g => ctx (.app g x)) fun u v hu hv heq =>
      (Term.app.inj (hinj (.app u x) (.app v x)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)) heq)).1
    have hx := ihx (fun y => ctx (.app f y)) fun u v hu hv heq =>
      (Term.app.inj (hinj (.app f u) (.app f v)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)) heq)).2
    obtain ⟨hf1, hf2⟩ := hf
    obtain ⟨hx1, hx2⟩ := hx
    dsimp only [sensitiveLeafCountIn]
    rw [hsplit]
    omega

/-- Each sensitive leaf contributes 1 or 2 class-exiting edits, so
`sensitiveLeafCount t ≤ exitEditCount t ≤ 2 * sensitiveLeafCount t`. -/
theorem sensitiveLeafCount_le_exitEditCount_and_le_two_mul (t : Term) :
    t.sensitiveLeafCount ≤ t.exitEditCount ∧ t.exitEditCount ≤ 2 * t.sensitiveLeafCount :=
  exitCountIn_bounds id t (fun _ _ _ _ h => h)

private theorem sensitiveLeafCountIn_le_aliveLeafCount (ctx : Term → Term)
    (hctx : ∀ a b : Term, (Algebra.denote a : Observation.Behavior) = Algebra.denote b →
      (Algebra.denote (ctx a) : Observation.Behavior) = Algebra.denote (ctx b))
    (t : Term) :
    t.sensitiveLeafCountIn ctx ≤ t.aliveLeafCount := by
  induction t generalizing ctx with
  | s | k | j =>
    unfold sensitiveLeafCountIn
    split <;> simp [aliveLeafCount]
  | app f x ihf ihx =>
    have hctx_f : ∀ a b : Term, (Algebra.denote a : Observation.Behavior) = Algebra.denote b →
        (Algebra.denote (ctx (.app a x)) : Observation.Behavior) = Algebra.denote (ctx (.app b x)) := by
      intro a b hab
      apply hctx
      change CombinatoryAlgebra.app (Algebra.denote a) (Algebra.denote x) =
        CombinatoryAlgebra.app (Algebra.denote b) (Algebra.denote x)
      rw [hab]
    have hctx_x : ∀ a b : Term, (Algebra.denote a : Observation.Behavior) = Algebra.denote b →
        (Algebra.denote (ctx (.app f a)) : Observation.Behavior) = Algebra.denote (ctx (.app f b)) := by
      intro a b hab
      apply hctx
      change CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote a) =
        CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote b)
      rw [hab]
    cases f with
    | s | k | j =>
      simp only [sensitiveLeafCountIn, aliveLeafCount]
      exact Nat.add_le_add (ihf _ hctx_f) (ihx _ hctx_x)
    | app f1 f2 =>
      cases f1 with
      | k =>
        have hdead : ∀ (ctx' : Term → Term) (u : Term),
            (∀ a b : Term, (Algebra.denote (ctx' a) : Observation.Behavior) = Algebra.denote (ctx' b)) →
            u.sensitiveLeafCountIn ctx' = 0 := by
          intro ctx' u hconst
          induction u generalizing ctx' with
          | s | k | j =>
            unfold sensitiveLeafCountIn
            split_ifs with h
            · obtain ⟨l, _, hne⟩ := h
              exact (hne (hconst l _)).elim
            · rfl
          | app a b iha ihb =>
            simp only [sensitiveLeafCountIn, iha (fun g => ctx' (.app g b)) (fun _ _ => hconst _ _),
              ihb (fun y => ctx' (.app a y)) (fun _ _ => hconst _ _)]
        have hx0 : x.sensitiveLeafCountIn (fun y => ctx (.app (.app .k f2) y)) = 0 := by
          apply hdead
          intro a b
          apply hctx
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote f2))
            (Algebra.denote a) =
            CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote f2))
            (Algebra.denote b)
          rw [CombinatoryAlgebra.app_k, CombinatoryAlgebra.app_k]
        have hf_bound := ihf (fun g => ctx (.app g x)) hctx_f
        have halive : (Term.app .k f2).aliveLeafCount = 1 + f2.aliveLeafCount := rfl
        simp only [sensitiveLeafCountIn, hx0, add_zero]
        exact hf_bound.trans_eq halive
      | s | j | app _ _ =>
        change (Term.app (.app _ f2) x).sensitiveLeafCountIn ctx ≤
          (Term.app _ f2).aliveLeafCount + x.aliveLeafCount
        simp only [sensitiveLeafCountIn]
        exact Nat.add_le_add (ihf _ hctx_f) (ihx _ hctx_x)

theorem sensitiveLeafCount_le_aliveLeafCount (t : Term) :
    t.sensitiveLeafCount ≤ t.aliveLeafCount :=
  sensitiveLeafCountIn_le_aliveLeafCount id (fun _ _ h => h) t

theorem exitEditCount_le_two_mul_aliveLeafCount (t : Term) :
    t.exitEditCount ≤ 2 * t.aliveLeafCount :=
  (t.sensitiveLeafCount_le_exitEditCount_and_le_two_mul).2.trans
    (Nat.mul_le_mul_left 2 t.sensitiveLeafCount_le_aliveLeafCount)

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

/-! ### 2. Singleton normalized term-clock exit conductance and leaf-sensitivity identity -/

/-- Minimum-to-maximum leaf production weight ratio `ρ_G ∈ (0, 1]`. -/
noncomputable def leafWeightRatio : ℝ :=
  min G.s (min G.k G.j) / max G.s (max G.k G.j)

theorem leafWeightRatio_pos : 0 < G.leafWeightRatio := by
  unfold leafWeightRatio
  have hmin : 0 < min G.s (min G.k G.j) := lt_min G.s_pos (lt_min G.k_pos G.j_pos)
  have hmax : 0 < max G.s (max G.k G.j) := lt_of_lt_of_le G.s_pos (le_max_left _ _)
  exact div_pos hmin hmax

theorem leafWeightRatio_le_one : G.leafWeightRatio ≤ 1 := by
  unfold leafWeightRatio
  have hmax : 0 < max G.s (max G.k G.j) := lt_of_lt_of_le G.s_pos (le_max_left _ _)
  rw [div_le_one hmax]
  exact (min_le_left _ _).trans (le_max_left _ _)

theorem leafWeightRatio_mul_weight_le_of_singleLeafEdit {t u : Term} (h : t.SingleLeafEdit u) :
    G.leafWeightRatio * G.weight t ≤ G.weight u := by
  have hleaf : ∀ a b : Term, a.IsLeaf → b.IsLeaf → G.leafWeightRatio * G.weight a ≤ G.weight b := by
    intro a b ha hb
    have hmax : 0 < max G.s (max G.k G.j) := lt_of_lt_of_le G.s_pos (le_max_left _ _)
    have ha_le : G.weight a ≤ max G.s (max G.k G.j) := by
      cases a with
      | s => exact le_max_left _ _
      | k => exact (le_max_left _ _).trans (le_max_right _ _)
      | j => exact (le_max_right _ _).trans (le_max_right _ _)
      | app _ _ => exact ha.elim
    have hb_ge : min G.s (min G.k G.j) ≤ G.weight b := by
      cases b with
      | s => exact min_le_left _ _
      | k => exact (min_le_right _ _).trans (min_le_left _ _)
      | j => exact (min_le_right _ _).trans (min_le_right _ _)
      | app _ _ => exact hb.elim
    unfold leafWeightRatio
    calc
      min G.s (min G.k G.j) / max G.s (max G.k G.j) * G.weight a
          ≤ min G.s (min G.k G.j) / max G.s (max G.k G.j) * max G.s (max G.k G.j) :=
            mul_le_mul_of_nonneg_left ha_le
              (div_nonneg (lt_min G.s_pos (lt_min G.k_pos G.j_pos)).le hmax.le)
      _ = min G.s (min G.k G.j) := div_mul_cancel₀ _ hmax.ne'
      _ ≤ G.weight b := hb_ge
  induction h with
  | leaf h => exact hleaf _ _ h.1 h.2.1
  | left _ x ih =>
    simp only [weight]
    have hnonneg : 0 ≤ G.app * G.weight x := mul_nonneg G.app_pos.le (G.weight_pos x).le
    calc
      G.leafWeightRatio * (G.app * (G.weight _ * G.weight x))
          = (G.app * G.weight x) * (G.leafWeightRatio * G.weight _) := by ring
      _ ≤ (G.app * G.weight x) * G.weight _ := mul_le_mul_of_nonneg_left ih hnonneg
      _ = G.app * (G.weight _ * G.weight x) := by ring
  | right f _ ih =>
    simp only [weight]
    have hnonneg : 0 ≤ G.app * G.weight f := mul_nonneg G.app_pos.le (G.weight_pos f).le
    calc
      G.leafWeightRatio * (G.app * (G.weight f * G.weight _))
          = (G.app * G.weight f) * (G.leafWeightRatio * G.weight _) := by ring
      _ ≤ (G.app * G.weight f) * G.weight _ := mul_le_mul_of_nonneg_left ih hnonneg
      _ = G.app * (G.weight f * G.weight _) := by ring

theorem weight_eq_of_singleLeafEdit_of_uniformLeaf
    (hunif : G.s = G.k ∧ G.k = G.j) {t u : Term} (h : t.SingleLeafEdit u) :
    G.weight t = G.weight u := by
  induction h with
  | @leaf a b h =>
    cases a <;> cases b <;> simp_all [Term.IsLeaf, weight]
  | left _ x ih => simp only [weight, ih]
  | right f _ ih => simp only [weight, ih]

/-- Per-term row exit flow under `MutationClock.perTerm` from a raw term `t`. -/
noncomputable def termExitFlow (t : Term) : ℝ :=
  ∑ u ∈ t.exitNeighbors, G.clockFlow .perTerm t u

theorem termExitFlow_nonneg (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    0 ≤ G.termExitFlow t :=
  Finset.sum_nonneg fun u _ => by
    rw [G.perTerm_clockFlow]
    exact G.infiniteLeafFlow_nonneg (critical := critical) t u

theorem termExitFlow_le (t : Term) :
    G.termExitFlow t ≤ G.infiniteMass t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ))) := by
  classical
  unfold termExitFlow Term.exitEditCount
  have hchoices : (t.leafChoices : ℝ) = 2 * (t.leafCount : ℝ) := by
    simp [Term.leafChoices, Term.leafCount]
  have hchoices_pos : 0 < 2 * (t.leafCount : ℝ) := by positivity [t.leafCount_pos]
  calc
    ∑ u ∈ t.exitNeighbors, G.clockFlow .perTerm t u
        ≤ ∑ _ ∈ t.exitNeighbors, G.infiniteMass t * (2 * (t.leafCount : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem : u ∈ t.leafNeighbors := (Finset.mem_filter.mp hu).1
          have hedit : t.SingleLeafEdit u := Term.mem_leafNeighbors.mp hmem
          rw [clockFlow, ite_eq_left hedit, clockRate, hchoices]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hchoices_pos.le)
    _ = G.infiniteMass t * ((t.exitNeighbors.card : ℝ) / (2 * (t.leafCount : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

theorem termExitFlow_ge (critical : 4 * G.app * G.leafWeight ≤ 1) (t : Term) :
    G.leafWeightRatio * (G.infiniteMass t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) ≤
      G.termExitFlow t := by
  classical
  unfold termExitFlow Term.exitEditCount
  have hchoices : (t.leafChoices : ℝ) = 2 * (t.leafCount : ℝ) := by
    simp [Term.leafChoices, Term.leafCount]
  have hchoices_pos : 0 < 2 * (t.leafCount : ℝ) := by positivity [t.leafCount_pos]
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical
  calc
    G.leafWeightRatio * (G.infiniteMass t * ((t.exitNeighbors.card : ℝ) / (2 * (t.leafCount : ℝ))))
        = ∑ _ ∈ t.exitNeighbors, (G.leafWeightRatio * G.infiniteMass t) * (2 * (t.leafCount : ℝ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ∑ u ∈ t.exitNeighbors, G.clockFlow .perTerm t u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hmem : u ∈ t.leafNeighbors := (Finset.mem_filter.mp hu).1
          have hedit : t.SingleLeafEdit u := Term.mem_leafNeighbors.mp hmem
          rw [clockFlow, ite_eq_left hedit, clockRate, hchoices]
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hchoices_pos.le)
          refine le_min ?_ ?_
          · exact mul_le_of_le_one_left (div_nonneg (G.weight_pos t).le hZ_pos.le) G.leafWeightRatio_le_one
          · unfold infiniteMass
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (G.leafWeightRatio_mul_weight_le_of_singleLeafEdit hedit) hZ_pos.le

theorem termExitFlow_eq_of_uniformLeaf (hunif : G.s = G.k ∧ G.k = G.j) (t : Term) :
    G.termExitFlow t = G.infiniteMass t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ))) := by
  classical
  unfold termExitFlow Term.exitEditCount
  have hchoices : (t.leafChoices : ℝ) = 2 * (t.leafCount : ℝ) := by
    simp [Term.leafChoices, Term.leafCount]
  calc
    ∑ u ∈ t.exitNeighbors, G.clockFlow .perTerm t u
        = ∑ _ ∈ t.exitNeighbors, G.infiniteMass t * (2 * (t.leafCount : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hmem : u ∈ t.leafNeighbors := (Finset.mem_filter.mp hu).1
          have hedit : t.SingleLeafEdit u := Term.mem_leafNeighbors.mp hmem
          have hweq : G.infiniteMass u = G.infiniteMass t := by
            unfold infiniteMass
            rw [G.weight_eq_of_singleLeafEdit_of_uniformLeaf hunif hedit]
          rw [clockFlow, ite_eq_left hedit, clockRate, hchoices, hweq, min_self]
    _ = G.infiniteMass t * ((t.exitNeighbors.card : ℝ) / (2 * (t.leafCount : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Total stationary term-clock exit flow out of the behavioral fiber `c`. -/
noncomputable def singletonExitFlow (c : Observation.Behavior) : ℝ :=
  open Classical in
  ∑' t : Term, if (Algebra.denote t : Observation.Behavior) = c then G.termExitFlow t else 0

/-- Singleton normalized term-clock exit conductance
`Φ_perTerm(c) = singletonExitFlow c / (G.fiberWeight c / G.totalWeight)`. -/
noncomputable def singletonExitConductance (c : Observation.Behavior) : ℝ :=
  G.singletonExitFlow c / (G.fiberWeight c / G.totalWeight)

/-- Conditional fiber expectation of `exitEditCount t / (2 * leafCount t)` on fiber `c`. -/
noncomputable def fiberExpectedExitFraction (c : Observation.Behavior) : ℝ :=
  (∑' t : Term, G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) /
    G.fiberWeight c

/-- Conditional fiber expectation of `sensitiveLeafCount t / leafCount t` on fiber `c`. -/
noncomputable def fiberExpectedSensitiveFraction (c : Observation.Behavior) : ℝ :=
  (∑' t : Term, G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ))) /
    G.fiberWeight c

theorem summable_fiberTermWeight_mul_exitFraction (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    Summable (fun t : Term => G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (G.summable_fiberTermWeight critical c)
  · exact mul_nonneg (G.fiberTermWeight_nonneg c t) (by positivity)
  · have hle : (t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity [t.leafCount_pos])]
      have h := t.exitEditCount_le_leafChoices
      have hcast : (t.exitEditCount : ℝ) ≤ (t.leafChoices : ℝ) := by exact_mod_cast h
      simpa [Term.leafChoices, Term.leafCount] using hcast
    exact mul_le_of_le_one_right (G.fiberTermWeight_nonneg c t) hle

theorem summable_fiberTermWeight_mul_sensitiveFraction (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    Summable (fun t : Term => G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (G.summable_fiberTermWeight critical c)
  · exact mul_nonneg (G.fiberTermWeight_nonneg c t) (by positivity)
  · have hle : (t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity [t.leafCount_pos])]
      exact_mod_cast t.sensitiveLeafCount_le_leafCount
    exact mul_le_of_le_one_right (G.fiberTermWeight_nonneg c t) hle

open Classical in
theorem summable_singletonExitFlow_terms (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    Summable (fun t : Term =>
      if (Algebra.denote t : Observation.Behavior) = c then G.termExitFlow t else 0) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (G.summable_infiniteMass critical)
  · split_ifs
    · exact G.termExitFlow_nonneg critical t
    · exact le_rfl
  · split_ifs
    · refine (G.termExitFlow_le t).trans ?_
      have hle : (t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity [t.leafCount_pos])]
        have hcast : (t.exitEditCount : ℝ) ≤ (t.leafChoices : ℝ) := by
          exact_mod_cast t.exitEditCount_le_leafChoices
        simpa [Term.leafChoices, Term.leafCount] using hcast
      exact mul_le_of_le_one_right (div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le) hle
    · exact div_nonneg (G.weight_pos t).le (G.totalWeight_pos critical).le

/-- **Exact leaf-sensitivity identity (uniform leaf weights):**
When `G.s = G.k = G.j`, the singleton normalized term-clock exit conductance
equals the conditional fiber expectation of `exitEditCount t / (2 * leafCount t)`. -/
theorem singletonExitConductance_eq_expectation_of_uniformLeaf
    (critical : 4 * G.app * G.leafWeight ≤ 1) (hunif : G.s = G.k ∧ G.k = G.j)
    (c : Observation.Behavior) :
    G.singletonExitConductance c = G.fiberExpectedExitFraction c := by
  classical
  unfold singletonExitConductance singletonExitFlow fiberExpectedExitFraction
  have hZ : G.totalWeight ≠ 0 := (G.totalWeight_pos critical).ne'
  have hnum : (∑' t : Term,
      if (Algebra.denote t : Observation.Behavior) = c then G.termExitFlow t else 0) =
      (∑' t : Term, G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) /
        G.totalWeight := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro t
    by_cases h : (Algebra.denote t : Observation.Behavior) = c
    · simp only [h, ite_true, fiberTermWeight, G.termExitFlow_eq_of_uniformLeaf hunif t, infiniteMass]
      ring
    · simp [h, fiberTermWeight]
  rw [hnum, div_div_div_cancel_right₀ hZ]

/-- **Exact leaf-sensitivity sandwich (general weights):**
For arbitrary positive grammar weights with `4 * G.app * G.leafWeight ≤ 1`,
`G.singletonExitConductance c` is within factor `G.leafWeightRatio` of
`G.fiberExpectedExitFraction c`. -/
theorem singletonExitConductance_sandwich (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    G.leafWeightRatio * G.fiberExpectedExitFraction c ≤ G.singletonExitConductance c ∧
      G.singletonExitConductance c ≤ G.fiberExpectedExitFraction c := by
  classical
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical
  have hfib_nn : 0 ≤ G.fiberWeight c := G.fiberWeight_nonneg c
  by_cases hfib : G.fiberWeight c = 0
  · simp [singletonExitConductance, fiberExpectedExitFraction, hfib]
  have hfib_pos : 0 < G.fiberWeight c := lt_of_le_of_ne hfib_nn (Ne.symm hfib)
  have hpi_pos : 0 < G.fiberWeight c / G.totalWeight := div_pos hfib_pos hZ_pos
  have hsum_exit := G.summable_fiberTermWeight_mul_exitFraction critical c
  have hsum_flow := G.summable_singletonExitFlow_terms critical c
  have hdiv_eq :
      G.fiberExpectedExitFraction c =
        ((∑' t : Term, G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) /
          G.totalWeight) / (G.fiberWeight c / G.totalWeight) := by
    unfold fiberExpectedExitFraction
    rw [div_div_div_cancel_right₀ hZ_pos.ne']
  constructor
  · rw [hdiv_eq, mul_div_assoc', singletonExitConductance]
    apply div_le_div_of_nonneg_right _ hpi_pos.le
    rw [mul_div_assoc', ← tsum_mul_left, ← tsum_div_const]
    refine ((hsum_exit.mul_left G.leafWeightRatio).div_const G.totalWeight).tsum_le_tsum ?_ hsum_flow
    intro t
    by_cases h : (Algebra.denote t : Observation.Behavior) = c
    · simp only [h, ite_true, fiberTermWeight]
      have hge := G.termExitFlow_ge critical t
      unfold infiniteMass at hge
      calc
        G.leafWeightRatio * (G.weight t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) /
            G.totalWeight
            = G.leafWeightRatio * (G.weight t / G.totalWeight *
                ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) := by ring
        _ ≤ G.termExitFlow t := hge
    · simp [h, fiberTermWeight]
  · rw [hdiv_eq, singletonExitConductance]
    apply div_le_div_of_nonneg_right _ hpi_pos.le
    rw [← tsum_div_const]
    refine hsum_flow.tsum_le_tsum ?_ (hsum_exit.div_const G.totalWeight)
    intro t
    by_cases h : (Algebra.denote t : Observation.Behavior) = c
    · simp only [h, ite_true, fiberTermWeight]
      have hle := G.termExitFlow_le t
      unfold infiniteMass at hle
      calc
        G.termExitFlow t ≤ G.weight t / G.totalWeight *
            ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ))) := hle
        _ = G.weight t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ))) / G.totalWeight := by ring
    · simp [h, fiberTermWeight]

/-- **Sensitive-leaf conductance sandwich:**
`(G.leafWeightRatio / 2) * E_c[S(t) / L(t)] ≤ Φ_perTerm(c) ≤ E_c[S(t) / L(t)]`. -/
theorem singletonExitConductance_sensitiveLeaf_sandwich (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    (G.leafWeightRatio / 2) * G.fiberExpectedSensitiveFraction c ≤ G.singletonExitConductance c ∧
      G.singletonExitConductance c ≤ G.fiberExpectedSensitiveFraction c := by
  obtain ⟨hlo, hhi⟩ := G.singletonExitConductance_sandwich critical c
  have hsum_exit := G.summable_fiberTermWeight_mul_exitFraction critical c
  have hsum_sens := G.summable_fiberTermWeight_mul_sensitiveFraction critical c
  have hfib_nn : 0 ≤ G.fiberWeight c := G.fiberWeight_nonneg c
  have h1 : (1 / 2 : ℝ) * G.fiberExpectedSensitiveFraction c ≤ G.fiberExpectedExitFraction c := by
    unfold fiberExpectedSensitiveFraction fiberExpectedExitFraction
    rw [mul_div_assoc', ← tsum_mul_left]
    apply div_le_div_of_nonneg_right _ hfib_nn
    refine (hsum_sens.mul_left (1 / 2 : ℝ)).tsum_le_tsum (fun t => ?_) hsum_exit
    have hs : (t.sensitiveLeafCount : ℝ) ≤ (t.exitEditCount : ℝ) := by
      exact_mod_cast (t.sensitiveLeafCount_le_exitEditCount_and_le_two_mul).1
    have hL : 0 < (t.leafCount : ℝ) := by positivity [t.leafCount_pos]
    calc
      (1 / 2 : ℝ) * (G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ)))
          = G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (2 * (t.leafCount : ℝ))) := by ring
      _ ≤ G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity))
            (G.fiberTermWeight_nonneg c t)
  have h2 : G.fiberExpectedExitFraction c ≤ G.fiberExpectedSensitiveFraction c := by
    unfold fiberExpectedSensitiveFraction fiberExpectedExitFraction
    apply div_le_div_of_nonneg_right _ hfib_nn
    refine hsum_exit.tsum_le_tsum (fun t => ?_) hsum_sens
    have hs : (t.exitEditCount : ℝ) ≤ 2 * (t.sensitiveLeafCount : ℝ) := by
      exact_mod_cast (t.sensitiveLeafCount_le_exitEditCount_and_le_two_mul).2
    have hL : 0 < (t.leafCount : ℝ) := by positivity [t.leafCount_pos]
    calc
      G.fiberTermWeight c t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))
          ≤ G.fiberTermWeight c t * ((2 * (t.sensitiveLeafCount : ℝ)) / (2 * (t.leafCount : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (by positivity))
              (G.fiberTermWeight_nonneg c t)
      _ = G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ)) := by
            congr 1; field_simp [hL.ne']
  constructor
  · calc
      (G.leafWeightRatio / 2) * G.fiberExpectedSensitiveFraction c
          = G.leafWeightRatio * ((1 / 2 : ℝ) * G.fiberExpectedSensitiveFraction c) := by ring
      _ ≤ G.leafWeightRatio * G.fiberExpectedExitFraction c :=
          mul_le_mul_of_nonneg_left h1 G.leafWeightRatio_pos.le
      _ ≤ G.singletonExitConductance c := hlo
  · exact hhi.trans h2

/-- Indicator test function for a single behavioral class `c`. -/
noncomputable def behaviorIndicator (c : Observation.Behavior) (b : Observation.Behavior) : ℝ :=
  open Classical in
  if b = c then 1 else 0

private theorem clockFlow_perTerm_symm (t u : Term) :
    G.clockFlow .perTerm t u = G.clockFlow .perTerm u t := by
  classical
  by_cases h : t.SingleLeafEdit u
  · have h' : u.SingleLeafEdit t := h.symm
    have hc : t.leafChoices = u.leafChoices := by
      simp [Term.leafChoices, Term.appCount_eq_of_singleLeafEdit h]
    simp only [clockFlow, h, h', ite_true, clockRate, hc, min_comm]
  · have h' : ¬ u.SingleLeafEdit t := fun hu => h hu.symm
    simp [clockFlow, h, h']

/-- The global term-clock variational gap is bounded above by the Rayleigh
quotient of any singleton indicator `behaviorIndicator c`. -/
theorem contextualGap_perTerm_le_singleton (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hpos : 0 < G.fiberWeight c) (hlt : G.fiberWeight c < G.totalWeight) :
    G.contextualGap .perTerm ≤
      ENNReal.ofReal (G.singletonExitConductance c / (1 - G.fiberWeight c / G.totalWeight)) := by
  classical
  let f := behaviorIndicator c
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical
  let π : ℝ := G.fiberWeight c / G.totalWeight
  have hπ_pos : 0 < π := div_pos hpos hZ_pos
  have hπ_lt : π < 1 := (div_lt_one hZ_pos).mpr hlt
  have h1mπ_pos : 0 < 1 - π := sub_pos.mpr hπ_lt
  have hmass_nn (t : Term) : 0 ≤ G.infiniteMass t :=
    div_nonneg (G.weight_pos t).le hZ_pos.le
  have hprob : ∑' t : Term, ENNReal.ofReal (G.infiniteMass t) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hmass_nn (G.summable_infiniteMass critical),
      G.infiniteMass_sum critical, ENNReal.ofReal_one]
  have hfib_mass : (∑' t : Term, if (Algebra.denote t : Observation.Behavior) = c then
      ENNReal.ofReal (G.infiniteMass t) else 0) = ENNReal.ofReal π := by
    have hsum : Summable (fun t : Term => G.fiberTermWeight c t / G.totalWeight) :=
      (G.summable_fiberTermWeight critical c).div_const G.totalWeight
    have hnn : ∀ t : Term, 0 ≤ G.fiberTermWeight c t / G.totalWeight := fun t =>
      div_nonneg (G.fiberTermWeight_nonneg c t) hZ_pos.le
    rw [show π = ∑' t : Term, G.fiberTermWeight c t / G.totalWeight by
      rw [tsum_div_const]; rfl, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    apply tsum_congr
    intro t
    by_cases h : (Algebra.denote t : Observation.Behavior) = c <;>
      simp [h, fiberTermWeight, infiniteMass]
  have hcompl_mass : (∑' t : Term, if (Algebra.denote t : Observation.Behavior) ≠ c then
      ENNReal.ofReal (G.infiniteMass t) else 0) = ENNReal.ofReal (1 - π) := by
    have hadd : (∑' t : Term, if (Algebra.denote t : Observation.Behavior) = c then
        ENNReal.ofReal (G.infiniteMass t) else 0) +
      (∑' t : Term, if (Algebra.denote t : Observation.Behavior) ≠ c then
        ENNReal.ofReal (G.infiniteMass t) else 0) = 1 := by
      rw [← ENNReal.tsum_add, ← hprob]
      apply tsum_congr
      intro t
      by_cases h : (Algebra.denote t : Observation.Behavior) = c <;> simp [h]
    rw [hfib_mass] at hadd
    have h1 : ENNReal.ofReal π + ENNReal.ofReal (1 - π) = 1 := by
      rw [← ENNReal.ofReal_add hπ_pos.le h1mπ_pos.le, add_sub_cancel, ENNReal.ofReal_one]
    exact WithTop.add_left_cancel ENNReal.ofReal_ne_top (hadd.trans h1.symm)
  have hvar : G.contextualVariance f = ENNReal.ofReal (2 * π * (1 - π)) := by
    have hdiff (t u : Term) :
        contextualDifference f t u =
          (if (Algebra.denote t : Observation.Behavior) = c ∧
              (Algebra.denote u : Observation.Behavior) ≠ c then 1 else 0) +
          (if (Algebra.denote t : Observation.Behavior) ≠ c ∧
              (Algebra.denote u : Observation.Behavior) = c then 1 else 0) := by
      unfold contextualDifference f behaviorIndicator
      by_cases ht : (Algebra.denote t : Observation.Behavior) = c <;>
        by_cases hu : (Algebra.denote u : Observation.Behavior) = c <;> simp [ht, hu]
    unfold contextualVariance
    simp_rw [hdiff, mul_add]
    rw [ENNReal.tsum_add]
    have hpart1 : (∑' p : Term × Term, G.redrawMass p *
        if (Algebra.denote p.1 : Observation.Behavior) = c ∧
           (Algebra.denote p.2 : Observation.Behavior) ≠ c then 1 else 0) =
        ENNReal.ofReal (π * (1 - π)) := by
      rw [ENNReal.tsum_prod']
      have hterm (t u : Term) :
          G.redrawMass (t, u) * (if (Algebra.denote t : Observation.Behavior) = c ∧
              (Algebra.denote u : Observation.Behavior) ≠ c then 1 else 0) =
            (if (Algebra.denote t : Observation.Behavior) = c then
              ENNReal.ofReal (G.infiniteMass t) else 0) *
            (if (Algebra.denote u : Observation.Behavior) ≠ c then
              ENNReal.ofReal (G.infiniteMass u) else 0) := by
        unfold redrawMass
        rw [ENNReal.ofReal_mul (hmass_nn t)]
        by_cases ht : (Algebra.denote t : Observation.Behavior) = c <;>
          by_cases hu : (Algebra.denote u : Observation.Behavior) = c <;> simp [ht, hu]
      simp_rw [hterm, ENNReal.tsum_mul_left, hcompl_mass, ENNReal.tsum_mul_right, hfib_mass,
        ← ENNReal.ofReal_mul hπ_pos.le]
    have hpart2 : (∑' p : Term × Term, G.redrawMass p *
        if (Algebra.denote p.1 : Observation.Behavior) ≠ c ∧
           (Algebra.denote p.2 : Observation.Behavior) = c then 1 else 0) =
        ENNReal.ofReal (π * (1 - π)) := by
      rw [ENNReal.tsum_prod']
      have hterm (t u : Term) :
          G.redrawMass (t, u) * (if (Algebra.denote t : Observation.Behavior) ≠ c ∧
              (Algebra.denote u : Observation.Behavior) = c then 1 else 0) =
            (if (Algebra.denote t : Observation.Behavior) ≠ c then
              ENNReal.ofReal (G.infiniteMass t) else 0) *
            (if (Algebra.denote u : Observation.Behavior) = c then
              ENNReal.ofReal (G.infiniteMass u) else 0) := by
        unfold redrawMass
        rw [ENNReal.ofReal_mul (hmass_nn t)]
        by_cases ht : (Algebra.denote t : Observation.Behavior) = c <;>
          by_cases hu : (Algebra.denote u : Observation.Behavior) = c <;> simp [ht, hu]
      simp_rw [hterm, ENNReal.tsum_mul_left, hfib_mass, ENNReal.tsum_mul_right, hcompl_mass,
        ← ENNReal.ofReal_mul h1mπ_pos.le, mul_comm (1 - π) π]
    rw [hpart1, hpart2, ← ENNReal.ofReal_add (mul_nonneg hπ_pos.le h1mπ_pos.le)
      (mul_nonneg hπ_pos.le h1mπ_pos.le)]
    congr 1; ring
  have henergy : G.contextualEnergy .perTerm f = ENNReal.ofReal (2 * G.singletonExitFlow c) := by
    have hdiff (t u : Term) :
        contextualDifference f t u =
          (if (Algebra.denote t : Observation.Behavior) = c ∧
              (Algebra.denote u : Observation.Behavior) ≠ c then 1 else 0) +
          (if (Algebra.denote t : Observation.Behavior) ≠ c ∧
              (Algebra.denote u : Observation.Behavior) = c then 1 else 0) := by
      unfold contextualDifference f behaviorIndicator
      by_cases ht : (Algebra.denote t : Observation.Behavior) = c <;>
        by_cases hu : (Algebra.denote u : Observation.Behavior) = c <;> simp [ht, hu]
    unfold contextualEnergy
    simp_rw [hdiff, mul_add]
    rw [ENNReal.tsum_add]
    have hdir : (∑' p : Term × Term, ENNReal.ofReal (G.clockFlow .perTerm p.1 p.2) *
        if (Algebra.denote p.1 : Observation.Behavior) = c ∧
           (Algebra.denote p.2 : Observation.Behavior) ≠ c then 1 else 0) =
        ENNReal.ofReal (G.singletonExitFlow c) := by
      rw [ENNReal.tsum_prod', singletonExitFlow,
        ENNReal.ofReal_tsum_of_nonneg (fun t => by
          split_ifs
          · exact G.termExitFlow_nonneg critical t
          · exact le_rfl) (G.summable_singletonExitFlow_terms critical c)]
      apply tsum_congr
      intro t
      by_cases ht : (Algebra.denote t : Observation.Behavior) = c
      · simp only [ht, true_and, ite_true, termExitFlow]
        rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => by
          rw [G.perTerm_clockFlow]
          exact G.infiniteLeafFlow_nonneg (critical := critical) t u)]
        rw [tsum_eq_sum (s := t.exitNeighbors)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hne : (Algebra.denote u : Observation.Behavior) ≠ c := by
            simpa [ht] using (Finset.mem_filter.mp hu).2
          simp [hne]
        · intro u hu
          by_cases hne : (Algebra.denote u : Observation.Behavior) ≠ c
          · have hnotmem : u ∉ t.leafNeighbors := fun hmem =>
              hu (Finset.mem_filter.mpr ⟨hmem, by simpa [ht] using hne⟩)
            have hnotedit : ¬ t.SingleLeafEdit u := fun he => hnotmem (Term.mem_leafNeighbors.mpr he)
            simp [clockFlow, hnotedit]
          · simp [hne]
      · simp [ht]
    have hrev : (∑' p : Term × Term, ENNReal.ofReal (G.clockFlow .perTerm p.1 p.2) *
        if (Algebra.denote p.1 : Observation.Behavior) ≠ c ∧
           (Algebra.denote p.2 : Observation.Behavior) = c then 1 else 0) =
        ENNReal.ofReal (G.singletonExitFlow c) := by
      rw [← hdir, ← (Equiv.prodComm Term Term).tsum_eq]
      apply tsum_congr
      rintro ⟨t, u⟩
      simp only [Equiv.prodComm_apply, Prod.swap, G.clockFlow_perTerm_symm u t, and_comm]
    have hflow_nn : 0 ≤ G.singletonExitFlow c :=
      tsum_nonneg fun t => by
        split_ifs
        · exact G.termExitFlow_nonneg critical t
        · exact le_rfl
    rw [hdir, hrev, ← ENNReal.ofReal_add hflow_nn hflow_nn]
    congr 1; ring
  have hvar_pos : 0 < 2 * π * (1 - π) := by positivity
  have hvar_ne_zero : G.contextualVariance f ≠ 0 := by
    rw [hvar]
    exact (ENNReal.ofReal_pos.mpr hvar_pos).ne'
  have hvar_ne_top : G.contextualVariance f ≠ ∞ := by
    rw [hvar]
    exact ENNReal.ofReal_ne_top
  refine (iInf_le _ ⟨f, hvar_ne_zero, hvar_ne_top⟩).trans_eq ?_
  rw [henergy, hvar, ← ENNReal.ofReal_div_of_pos hvar_pos]
  congr 1
  unfold singletonExitConductance
  change 2 * G.singletonExitFlow c / (2 * π * (1 - π)) = G.singletonExitFlow c / π / (1 - π)
  field_simp [hπ_pos.ne', h1mπ_pos.ne']

end Hstar.Diffusion.GrammarWeights

/-! ### 3. Minimal-representative sensitivity structure -/

namespace Hstar.Term

/-- One-hole syntactic contexts in SKJ terms (stored inside-out as frames). -/
inductive Ctx
  | hole
  | appLeft (x : Term) (C : Ctx)
  | appRight (f : Term) (C : Ctx)

/-- Plug a term into the hole of a one-hole context. -/
def Ctx.plug : Ctx → Term → Term
  | .hole, t => t
  | .appLeft x C, t => C.plug (.app t x)
  | .appRight f C, t => C.plug (.app f t)

theorem Ctx.plug_denote_congr (C : Ctx) {a b : Term}
    (h : (Algebra.denote a : Observation.Behavior) = Algebra.denote b) :
    (Algebra.denote (C.plug a) : Observation.Behavior) = Algebra.denote (C.plug b) := by
  induction C generalizing a b with
  | hole => exact h
  | appLeft x C ih =>
    apply ih
    change CombinatoryAlgebra.app (Algebra.denote a) (Algebra.denote x) =
      CombinatoryAlgebra.app (Algebra.denote b) (Algebra.denote x)
    rw [h]
  | appRight f C ih =>
    apply ih
    change CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote a) =
      CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote b)
    rw [h]

theorem Ctx.plug_leafCount_lt (C : Ctx) {a b : Term} (h : a.leafCount < b.leafCount) :
    (C.plug a).leafCount < (C.plug b).leafCount := by
  induction C generalizing a b with
  | hole => exact h
  | appLeft x C ih => apply ih; simp only [leafCount_app]; omega
  | appRight f C ih => apply ih; simp only [leafCount_app]; omega

theorem Ctx.plug_singleLeafEdit (C : Ctx) {a b : Term} (h : a.SingleLeafEdit b) :
    (C.plug a).SingleLeafEdit (C.plug b) := by
  induction C generalizing a b with
  | hole => exact h
  | appLeft x C ih => exact ih (h.left x)
  | appRight f C ih => exact ih (h.right f)

/-- A term is minimal-leafCount in its `H*`-class if no equivalent term has fewer leaves. -/
def IsMinimalLeaves (t : Term) : Prop :=
  ∀ u : Term, (Algebra.denote u : Observation.Behavior) = Algebra.denote t →
    t.leafCount ≤ u.leafCount

/-- **Head-application sensitivity theorem (minimal-leafCount):**
In any minimal-leafCount representative `t = C[app (app l x) y]` with leaf `l`,
we have `l ≠ .k`, and the single-leaf edit `l ↦ .k` strictly changes the behavior
(since `C[app (app .k x) y]` has the same behavior as the strictly smaller term `C[x]`). -/
theorem head_app_sensitive_of_minimalLeaves (C : Ctx) {l x y : Term} (hl : l.IsLeaf)
    (hmin : (C.plug (.app (.app l x) y)).IsMinimalLeaves) :
    l ≠ .k ∧
      (C.plug (.app (.app l x) y)).SingleLeafEdit (C.plug (.app (.app .k x) y)) ∧
      (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) ≠
        Algebra.denote (C.plug (.app (.app l x) y)) := by
  have hlt : (C.plug x).leafCount < (C.plug (.app (.app l x) y)).leafCount := by
    apply C.plug_leafCount_lt
    simp only [leafCount_app]
    have hx := l.leafCount_pos
    have hy := y.leafCount_pos
    omega
  have hden_k : (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) =
      Algebra.denote (C.plug x) :=
    C.plug_denote_congr (CombinatoryAlgebra.app_k (Algebra.denote x) (Algebra.denote y))
  have hne : (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) ≠
      Algebra.denote (C.plug (.app (.app l x) y)) := by
    intro heq
    have hle := hmin (C.plug x) (hden_k.symm.trans heq)
    omega
  have hlk : l ≠ .k := by
    intro rfl
    exact hne rfl
  have hedit : (C.plug (.app (.app l x) y)).SingleLeafEdit (C.plug (.app (.app .k x) y)) :=
    C.plug_singleLeafEdit (((LeafEdit.leaf ⟨hl, trivial, hlk⟩).left x).left y)
  exact ⟨hlk, hedit, hne⟩

private theorem aliveLeafCount_eq_leafCount_of_minimalLeaves_ctx (C : Ctx) (t : Term)
    (hmin : (C.plug t).IsMinimalLeaves) : t.aliveLeafCount = t.leafCount := by
  induction t generalizing C with
  | s | k | j => rfl
  | app f x ihf ihx =>
    cases f with
    | s | k | j =>
      have hf := ihf (.appLeft x C) hmin
      have hx := ihx (.appRight _ C) hmin
      simp only [aliveLeafCount, leafCount_app] at hf hx ⊢
      omega
    | app f1 f2 =>
      cases f1 with
      | k =>
        exact False.elim ((head_app_sensitive_of_minimalLeaves C (l := .k) trivial hmin).1 rfl)
      | s | j | app _ _ =>
        have hf := ihf (.appLeft x C) hmin
        have hx := ihx (.appRight _ C) hmin
        rw [leafCount_app]
        change (Term.app _ f2).aliveLeafCount + x.aliveLeafCount = _
        omega

/-- Every minimal-leafCount representative has no syntactic `K`-redexes, so all of its
leaves are `K`-alive. -/
theorem aliveLeafCount_eq_leafCount_of_minimalLeaves {t : Term} (hmin : t.IsMinimalLeaves) :
    t.aliveLeafCount = t.leafCount :=
  aliveLeafCount_eq_leafCount_of_minimalLeaves_ctx .hole t hmin

/-- Right-leaning binary spines `l₁ (l₂ (... (lₙ₋₁ lₙ)))` of primitive leaves. -/
def IsRightSpine : Term → Prop
  | .s | .k | .j => True
  | .app f x => f.IsLeaf ∧ x.IsRightSpine

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

theorem Ctx_plug_weight_lt (C : Term.Ctx) {a b : Term} (h : G.weight a < G.weight b) :
    G.weight (C.plug a) < G.weight (C.plug b) := by
  induction C generalizing a b with
  | hole => exact h
  | appLeft x C ih =>
    apply ih
    simp only [weight]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h (G.weight_pos x)) G.app_pos
  | appRight f C ih =>
    apply ih
    simp only [weight]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (G.weight_pos f)) G.app_pos

/-- A term is maximal-weight in its `H*`-class if no equivalent term has larger grammar weight. -/
def IsMaximalWeight (t : Term) : Prop :=
  ∀ u : Term, (Algebra.denote u : Observation.Behavior) = Algebra.denote t →
    G.weight u ≤ G.weight t

/-- **Head-application sensitivity theorem (maximal-weight):**
Whenever `4 * G.app * G.leafWeight ≤ 1`, in any maximal-weight representative
`t = C[app (app l x) y]` with leaf `l`, we have `l ≠ .k` and replacing `l` with `.k`
exits the behavioral class. -/
theorem head_app_sensitive_of_maximalWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    (C : Term.Ctx) {l x y : Term} (hl : l.IsLeaf)
    (hmax : G.IsMaximalWeight (C.plug (.app (.app l x) y))) :
    l ≠ .k ∧
      (C.plug (.app (.app l x) y)).SingleLeafEdit (C.plug (.app (.app .k x) y)) ∧
      (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) ≠
        Algebra.denote (C.plug (.app (.app l x) y)) := by
  have hy_le : G.weight y ≤ G.totalWeight :=
    (G.weight_le_fiberWeight critical y).trans (G.fiberWeight_le_totalWeight critical _)
  have hfac_lt : G.app ^ 2 * G.k * G.weight y < 1 := by
    have h1 : G.app ^ 2 * G.k * G.weight y ≤ G.delta := by
      unfold delta
      exact mul_le_mul_of_nonneg_left hy_le (mul_nonneg (sq_nonneg _) G.k_pos.le)
    exact h1.trans_lt (G.delta_lt_one critical)
  have hwt_lt : G.weight (C.plug (.app (.app .k x) y)) < G.weight (C.plug x) := by
    apply G.Ctx_plug_weight_lt C
    have hkw : G.weight (.app (.app .k x) y) = (G.app ^ 2 * G.k * G.weight y) * G.weight x := by
      simp only [weight]; ring
    rw [hkw]
    exact (mul_lt_mul_of_pos_right hfac_lt (G.weight_pos x)).trans_eq (one_mul _)
  have hden_k : (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) =
      Algebra.denote (C.plug x) :=
    C.plug_denote_congr (CombinatoryAlgebra.app_k (Algebra.denote x) (Algebra.denote y))
  have hne : (Algebra.denote (C.plug (.app (.app .k x) y)) : Observation.Behavior) ≠
      Algebra.denote (C.plug (.app (.app l x) y)) := by
    intro heq
    have hle : G.weight (C.plug x) ≤ G.weight (C.plug (.app (.app l x) y)) :=
      hmax (C.plug x) (hden_k.symm.trans heq)
    have hlk_or : l = .k ∨ l ≠ .k := eq_or_ne l .k
    rcases hlk_or with rfl | _
    · linarith
    · -- Wait: for l ≠ .k we use `G.app^2 * G.weight l * G.weight y < 1`!
      have hl_lt : G.weight l < G.leafWeight := by
        cases l with
        | s => unfold leafWeight weight; linarith [G.k_pos, G.j_pos]
        | k => unfold leafWeight weight; linarith [G.s_pos, G.j_pos]
        | j => unfold leafWeight weight; linarith [G.s_pos, G.k_pos]
        | app _ _ => exact hl.elim
      have hZ_le : G.totalWeight ≤ 2 * G.leafWeight := G.totalWeight_le critical
      have hfac_l : G.app ^ 2 * G.weight l * G.weight y < 1 := by
        have h1 : G.app ^ 2 * G.weight l * G.weight y < G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) := by
          have ha2 : 0 < G.app ^ 2 := sq_pos_of_pos G.app_pos
          calc
            G.app ^ 2 * G.weight l * G.weight y
                < G.app ^ 2 * G.leafWeight * G.weight y :=
                  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hl_lt ha2) (G.weight_pos y)
            _ ≤ G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) :=
                  mul_le_mul_of_nonneg_left (hy_le.trans hZ_le) (mul_nonneg ha2.le G.leafWeight_pos.le)
        have h2 : G.app ^ 2 * G.leafWeight * (2 * G.leafWeight) ≤ 1 / 8 := by
          have hprod : G.app * G.leafWeight ≤ 1 / 4 := by linarith
          have hsq : (G.app * G.leafWeight) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg G.app_pos.le G.leafWeight_pos.le) hprod 2
          nlinarith only [hsq]
        linarith
      have hwt_l_lt : G.weight (C.plug (.app (.app l x) y)) < G.weight (C.plug x) := by
        apply G.Ctx_plug_weight_lt C
        have hlw : G.weight (.app (.app l x) y) = (G.app ^ 2 * G.weight l * G.weight y) * G.weight x := by
          simp only [weight]; ring
        rw [hlw]
        exact (mul_lt_mul_of_pos_right hfac_l (G.weight_pos x)).trans_eq (one_mul _)
      linarith
  have hlk : l ≠ .k := by
    intro rfl
    exact hne rfl
  have hedit : (C.plug (.app (.app l x) y)).SingleLeafEdit (C.plug (.app (.app .k x) y)) :=
    C.plug_singleLeafEdit (((LeafEdit.leaf ⟨hl, trivial, hlk⟩).left x).left y)
  exact ⟨hlk, hedit, hne⟩

end Hstar.Diffusion.GrammarWeights

namespace Hstar.Observation.Behavior

private theorem app_k_injective : Function.Injective (app (Algebra.denote .k)) := by
  intro a b h
  have h' := congrArg (fun f => app f ⊥) h
  simpa [k_apply] using h'

private theorem app_j_injective : Function.Injective (app (Algebra.denote .j)) := by
  intro a b h
  have h' := congrArg (fun f => app f ⊥) h
  change a ⊔ ⊥ = b ⊔ ⊥ at h'
  simpa using h'

private theorem behavior_s_apply (f g x : Behavior) :
    app (app (app (Algebra.denote .s) f) g) x = app (app f x) (app g x) :=
  CombinatoryAlgebra.app_s (D := Behavior) f g x

private theorem app_s_injective : Function.Injective (app (Algebra.denote .s)) := by
  intro a b h
  apply ext; intro y; apply ext; intro z
  have h' := congrArg (fun f => app (app f (app (Algebra.denote .k) z)) y) h
  simpa [behavior_s_apply, k_apply] using h'

private theorem app_leaf_injective {l : Term} (hl : l.IsLeaf) :
    Function.Injective (app (Algebra.denote l)) := by
  cases l with
  | s => exact app_s_injective
  | k => exact app_k_injective
  | j => exact app_j_injective
  | app _ _ => exact hl.elim

private theorem k_ne_j : (Algebra.denote .k : Behavior) ≠ Algebra.denote .j := by
  intro h
  have h' := congrArg (fun f => app (app f ⊥) Top.top) h
  rw [k_apply] at h'
  change (⊥ : Behavior) = ⊥ ⊔ Top.top at h'
  rw [bot_sup_eq] at h'
  exact bot_ne_top h'

private theorem s_ne_j : (Algebra.denote .s : Behavior) ≠ Algebra.denote .j := by
  intro h
  have h' := congrArg (fun f => app (app (app f ⊥) Top.top) ⊥) h
  rw [behavior_s_apply] at h'
  change app (app (⊥ : Behavior) ⊥) (app Top.top ⊥) = app (⊥ ⊔ Top.top) ⊥ at h'
  simp only [bot_apply, bot_sup_eq, top_apply] at h'
  exact bot_ne_top h'

private theorem app_k_eq_app_j_iff (x : Behavior) :
    app (Algebra.denote .k) x = app (Algebra.denote .j) x ↔ x = Top.top := by
  constructor
  · intro h
    have h' := congrArg (fun f => app f Top.top) h
    rw [k_apply] at h'
    change x = x ⊔ Top.top at h'
    simpa using h'
  · rintro rfl
    apply ext; intro y
    rw [k_apply]
    change (Top.top : Behavior) = Top.top ⊔ y
    simp

end Hstar.Observation.Behavior

namespace Hstar.Term

private theorem sensitiveLeafCountIn_rightSpine (C : Ctx) (t : Term)
    (hinj : ∀ a b : Term, (Algebra.denote (C.plug a) : Observation.Behavior) = Algebra.denote (C.plug b) →
      (Algebra.denote a : Observation.Behavior) = Algebra.denote b)
    (hspine : t.IsRightSpine) (hmin : (C.plug t).IsMinimalLeaves) :
    t.sensitiveLeafCountIn C.plug = t.leafCount := by
  classical
  induction t generalizing C with
  | s =>
    unfold sensitiveLeafCountIn
    have hex : ∃ l ∈ Term.s.leafNeighbors,
        (Algebra.denote (C.plug l) : Observation.Behavior) ≠ Algebra.denote (C.plug .s) :=
      ⟨.j, by decide, fun h => Observation.Behavior.s_ne_j (hinj .j .s h).symm⟩
    simp [hex]
  | k =>
    unfold sensitiveLeafCountIn
    have hex : ∃ l ∈ Term.k.leafNeighbors,
        (Algebra.denote (C.plug l) : Observation.Behavior) ≠ Algebra.denote (C.plug .k) :=
      ⟨.j, by decide, fun h => Observation.Behavior.k_ne_j (hinj .j .k h).symm⟩
    simp [hex]
  | j =>
    unfold sensitiveLeafCountIn
    have hex : ∃ l ∈ Term.j.leafNeighbors,
        (Algebra.denote (C.plug l) : Observation.Behavior) ≠ Algebra.denote (C.plug .j) :=
      ⟨.k, by decide, fun h => Observation.Behavior.k_ne_j (hinj .k .j h)⟩
    simp [hex]
  | app f x ihf ihx =>
    obtain ⟨hf_leaf, hx_spine⟩ := hspine
    have hinj_x : ∀ a b : Term,
        (Algebra.denote ((Ctx.appRight f C).plug a) : Observation.Behavior) =
          Algebra.denote ((Ctx.appRight f C).plug b) →
        (Algebra.denote a : Observation.Behavior) = Algebra.denote b := by
      intro a b h
      exact Observation.Behavior.app_leaf_injective hf_leaf (hinj (.app f a) (.app f b) h)
    have hx_eq := ihx (.appRight f C) hinj_x hx_spine hmin
    have hf_sens : f.sensitiveLeafCountIn (fun g => C.plug (.app g x)) = 1 := by
      have hkj_ne : (Algebra.denote (C.plug (.app .k x)) : Observation.Behavior) ≠
          Algebra.denote (C.plug (.app .j x)) := by
        intro heq
        have h1 : Observation.Behavior.app (Algebra.denote .k) (Algebra.denote x) =
            Observation.Behavior.app (Algebra.denote .j) (Algebra.denote x) :=
          hinj (.app .k x) (.app .j x) heq
        have hx_top : (Algebra.denote x : Observation.Behavior) = Top.top :=
          (Observation.Behavior.app_k_eq_app_j_iff _).mp h1
        have hfx_eq_x : (Algebra.denote (.app f x) : Observation.Behavior) = Algebra.denote x := by
          cases f with
          | k =>
            apply Observation.Behavior.ext; intro y
            change Observation.Behavior.app (Observation.Behavior.app (Algebra.denote .k) (Algebra.denote x)) y =
              Observation.Behavior.app (Algebra.denote x) y
            rw [Observation.Behavior.k_apply, hx_top, Observation.Behavior.top_apply]
          | j =>
            apply Observation.Behavior.ext; intro y
            change (Algebra.denote x : Observation.Behavior) ⊔ y = Observation.Behavior.app (Algebra.denote x) y
            rw [hx_top, Observation.Behavior.top_apply, top_sup_eq]
          | s =>
            apply Observation.Behavior.ext; intro y; apply Observation.Behavior.ext; intro z
            change Observation.Behavior.app (Observation.Behavior.app
              (Observation.Behavior.app (Algebra.denote .s) (Algebra.denote x)) y) z =
              Observation.Behavior.app (Observation.Behavior.app (Algebra.denote x) y) z
            rw [show Observation.Behavior.app (Observation.Behavior.app
              (Observation.Behavior.app (Algebra.denote .s) (Algebra.denote x)) y) z =
              Observation.Behavior.app (Observation.Behavior.app (Algebra.denote x) z)
                (Observation.Behavior.app y z) from CombinatoryAlgebra.app_s _ _ _,
              hx_top, Observation.Behavior.top_apply,
              Observation.Behavior.top_apply, Observation.Behavior.top_apply,
              Observation.Behavior.top_apply]
          | app _ _ => exact hf_leaf.elim
        have hle := hmin (C.plug x) (C.plug_denote_congr hfx_eq_x).symm
        have hlt : (C.plug x).leafCount < (C.plug (.app f x)).leafCount := by
          apply C.plug_leafCount_lt
          simp only [leafCount_app]
          have := f.leafCount_pos
          omega
        omega
      cases f with
      | s =>
        unfold sensitiveLeafCountIn
        have hex : ∃ l ∈ Term.s.leafNeighbors,
            (Algebra.denote (C.plug (.app l x)) : Observation.Behavior) ≠
              Algebra.denote (C.plug (.app .s x)) := by
          by_cases hk : (Algebra.denote (C.plug (.app .k x)) : Observation.Behavior) =
              Algebra.denote (C.plug (.app .s x))
          · exact ⟨.j, by decide, fun hj => hkj_ne (hk.trans hj.symm)⟩
          · exact ⟨.k, by decide, hk⟩
        simp [hex]
      | k =>
        unfold sensitiveLeafCountIn
        have hex : ∃ l ∈ Term.k.leafNeighbors,
            (Algebra.denote (C.plug (.app l x)) : Observation.Behavior) ≠
              Algebra.denote (C.plug (.app .k x)) :=
          ⟨.j, by decide, hkj_ne.symm⟩
        simp [hex]
      | j =>
        unfold sensitiveLeafCountIn
        have hex : ∃ l ∈ Term.j.leafNeighbors,
            (Algebra.denote (C.plug (.app l x)) : Observation.Behavior) ≠
              Algebra.denote (C.plug (.app .j x)) :=
          ⟨.k, by decide, hkj_ne⟩
        simp [hex]
      | app _ _ => exact hf_leaf.elim
    have hf_leaf_one : f.leafCount = 1 := by
      cases f with
      | s | k | j => rfl
      | app _ _ => exact hf_leaf.elim
    simp only [sensitiveLeafCountIn, hf_sens, leafCount_app, hf_leaf_one]
    exact congrArg (1 + ·) hx_eq

/-- **Right-leaning spine sensitivity theorem:** Every leaf in a minimal-leafCount
right-leaning spine is sensitive (`sensitiveLeafCount t = t.leafCount`). -/
theorem sensitiveLeafCount_eq_leafCount_of_minimal_rightSpine {t : Term}
    (hspine : t.IsRightSpine) (hmin : t.IsMinimalLeaves) :
    t.sensitiveLeafCount = t.leafCount :=
  sensitiveLeafCountIn_rightSpine .hole t (fun _ _ h => h) hspine hmin

end Hstar.Term

/-! ### 4. Finite critical alive-leaf moment and finite critical quotient per-leaf flow -/

namespace Hstar.Term

/-- Whether a term has the syntactic form `Term.app .k a`. -/
def isKApp : Term → Bool
  | .app .k _ => true
  | _ => false

theorem aliveLeafCount_app_eq_ite (f x : Term) :
    (Term.app f x).aliveLeafCount =
      f.aliveLeafCount + if f.isKApp then 0 else x.aliveLeafCount := by
  cases f with
  | s | k | j => simp [isKApp, aliveLeafCount]
  | app f1 f2 =>
    cases f1 with
    | k =>
      simp only [isKApp, ite_true, add_zero]
      rfl
    | s | j | app _ _ =>
      simp only [isKApp, Bool.false_eq_true, ite_false]
      rfl

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

/-- Sum of `G.weight t * aliveLeafCount t` over terms of depth at most `n`. -/
noncomputable def depthAliveLeaves (n : ℕ) : ℝ :=
  ∑ t ∈ Term.depthTerms n, G.weight t * (t.aliveLeafCount : ℝ)

theorem depthAliveLeaves_nonneg (n : ℕ) : 0 ≤ G.depthAliveLeaves n :=
  Finset.sum_nonneg fun t _ => mul_nonneg (G.weight_pos t).le (Nat.cast_nonneg _)

theorem depthAliveLeaves_zero : G.depthAliveLeaves 0 = G.leafWeight := by
  norm_num [depthAliveLeaves, Term.depthTerms, weight, leafWeight, Term.aliveLeafCount, add_assoc]

private theorem sum_kApp_depthTerms_succ (n : ℕ) :
    ∑ f ∈ (Term.depthTerms (n + 1)).filter (fun f => f.isKApp), G.weight f =
      G.app * G.k * G.depthPartition n := by
  have hmap : (Term.depthTerms (n + 1)).filter (fun f => f.isKApp) =
      (Term.depthTerms n).map
        ⟨fun a => Term.app .k a, fun _ _ h => (Term.app.inj h).2⟩ := by
    ext f
    simp only [Finset.mem_filter, Term.mem_depthTerms, Finset.mem_map]
    constructor
    · rintro ⟨hd, hk⟩
      cases f with
      | s | k | j => simp [Term.isKApp] at hk
      | app f1 f2 =>
        cases f1 with
        | k =>
          simp only [Term.depth, Nat.zero_le, max_eq_right, Nat.succ_le_succ_iff] at hd
          exact ⟨f2, hd, rfl⟩
        | s | j | app _ _ => simp [Term.isKApp] at hk
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, rfl⟩
      change max (Term.depth .k) a.depth + 1 ≤ n + 1
      simp only [Term.depth, Nat.zero_le, max_eq_right, Nat.succ_le_succ_iff]
      exact ha
  rw [hmap, Finset.sum_map]
  change ∑ x ∈ Term.depthTerms n, G.weight (.app .k x) = _
  simp only [weight, ← Finset.mul_sum, depthPartition]
  ring

private theorem depthAliveLeaves_succ_succ (n : ℕ) :
    G.depthAliveLeaves (n + 2) =
      G.leafWeight +
        (2 * G.app * G.depthPartition (n + 1) - G.app ^ 2 * G.k * G.depthPartition n) *
          G.depthAliveLeaves (n + 1) := by
  unfold depthAliveLeaves
  rw [Term.sum_depthTerms_succ]
  have h0 : ∑ t ∈ Term.depthTerms 0, G.weight t * (t.aliveLeafCount : ℝ) = G.leafWeight :=
    G.depthAliveLeaves_zero
  rw [h0]
  congr 1
  have hsplit : ∀ f x : Term,
      G.weight (.app f x) * ((Term.app f x).aliveLeafCount : ℝ) =
        G.app * (G.weight f * (f.aliveLeafCount : ℝ)) * G.weight x +
        G.app * (if f.isKApp then 0 else G.weight f) * (G.weight x * (x.aliveLeafCount : ℝ)) := by
    intro f x
    rw [weight, Term.aliveLeafCount_app_eq_ite]
    cases f.isKApp <;> simp <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpart1 : (∑ f ∈ Term.depthTerms (n + 1), ∑ x ∈ Term.depthTerms (n + 1),
      G.app * (G.weight f * (f.aliveLeafCount : ℝ)) * G.weight x) =
      G.app * G.depthPartition (n + 1) * G.depthAliveLeaves (n + 1) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← depthPartition, ← Finset.mul_sum, ← depthAliveLeaves]
    ring
  have hnotk : ∑ f ∈ Term.depthTerms (n + 1), (if f.isKApp then (0 : ℝ) else G.weight f) =
      G.depthPartition (n + 1) - G.app * G.k * G.depthPartition n := by
    have hadd : (∑ f ∈ Term.depthTerms (n + 1), if f.isKApp then G.weight f else 0) +
        (∑ f ∈ Term.depthTerms (n + 1), if f.isKApp then 0 else G.weight f) =
        G.depthPartition (n + 1) := by
      rw [← Finset.sum_add_distrib]
      unfold depthPartition
      refine Finset.sum_congr rfl fun f _ => ?_
      cases f.isKApp <;> simp
    have hk : (∑ f ∈ Term.depthTerms (n + 1), if f.isKApp then G.weight f else 0) =
        G.app * G.k * G.depthPartition n := by
      rw [← Finset.sum_filter]
      exact G.sum_kApp_depthTerms_succ n
    linarith
  have hpart2 : (∑ f ∈ Term.depthTerms (n + 1), ∑ x ∈ Term.depthTerms (n + 1),
      G.app * (if f.isKApp then 0 else G.weight f) * (G.weight x * (x.aliveLeafCount : ℝ))) =
      G.app * (G.depthPartition (n + 1) - G.app * G.k * G.depthPartition n) *
        G.depthAliveLeaves (n + 1) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← depthAliveLeaves, ← Finset.mul_sum, hnotk]
  rw [hpart1, hpart2, ← depthAliveLeaves]
  ring

private theorem depthPartition_ge_leafWeight (n : ℕ) : G.leafWeight ≤ G.depthPartition n := by
  rw [← G.depthPartition_zero]
  unfold depthPartition
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => (G.weight_pos t).le)
  exact Term.mem_depthTerms.mpr ((Term.mem_depthTerms.mp ht).trans (Nat.zero_le n))

/-- **Finite critical alive-leaf moment (summability):**
Even at the critical threshold `4 * G.app * G.leafWeight = 1` where total weighted
leaf count diverges, the weighted `K`-alive leaf count is summable. -/
theorem summable_weight_aliveLeafCount (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun t : Term => G.weight t * (t.aliveLeafCount : ℝ)) := by
  let c : ℝ := G.app ^ 2 * G.k * G.leafWeight
  have hc_pos : 0 < c := mul_pos (mul_pos (sq_pos_of_pos G.app_pos) G.k_pos) G.leafWeight_pos
  have hc_lt_one : c < 1 := by
    have hk : G.k < G.leafWeight := by unfold leafWeight; linarith [G.s_pos, G.j_pos]
    have h1 : c < G.app ^ 2 * G.leafWeight * G.leafWeight := by
      unfold c
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk (sq_pos_of_pos G.app_pos)) G.leafWeight_pos
    have h2 : G.app ^ 2 * G.leafWeight * G.leafWeight ≤ 1 / 16 := by
      have hprod : G.app * G.leafWeight ≤ 1 / 4 := by linarith
      have hsq : (G.app * G.leafWeight) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg G.app_pos.le G.leafWeight_pos.le) hprod 2
      nlinarith only [hsq]
    linarith
  let M : ℝ := max (G.depthAliveLeaves 1) (G.leafWeight / c)
  have hM_ge1 : G.depthAliveLeaves 1 ≤ M := le_max_left _ _
  have hM_ge2 : G.leafWeight / c ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := (G.depthAliveLeaves_nonneg 1).trans hM_ge1
  have hbound : ∀ n : ℕ, G.depthAliveLeaves (n + 1) ≤ M := by
    intro n
    induction n with
    | zero => exact hM_ge1
    | succ n ih =>
      rw [G.depthAliveLeaves_succ_succ]
      have hZ1 : G.depthPartition (n + 1) ≤ 2 * G.leafWeight := G.depthPartition_le critical (n + 1)
      have hZ0 : G.leafWeight ≤ G.depthPartition n := G.depthPartition_ge_leafWeight n
      have hcoeff : 2 * G.app * G.depthPartition (n + 1) - G.app ^ 2 * G.k * G.depthPartition n ≤ 1 - c := by
        have h1 : 2 * G.app * G.depthPartition (n + 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) G.app_pos.le)
          linarith
        have h2 : c ≤ G.app ^ 2 * G.k * G.depthPartition n := by
          unfold c
          exact mul_le_mul_of_nonneg_left hZ0 (mul_nonneg (sq_nonneg _) G.k_pos.le)
        linarith
      have hstep : (2 * G.app * G.depthPartition (n + 1) - G.app ^ 2 * G.k * G.depthPartition n) *
          G.depthAliveLeaves (n + 1) ≤ (1 - c) * M := by
        have h1c_nn : 0 ≤ 1 - c := by linarith
        calc
          (2 * G.app * G.depthPartition (n + 1) - G.app ^ 2 * G.k * G.depthPartition n) *
              G.depthAliveLeaves (n + 1)
              ≤ (1 - c) * G.depthAliveLeaves (n + 1) :=
                mul_le_mul_of_nonneg_right hcoeff (G.depthAliveLeaves_nonneg _)
          _ ≤ (1 - c) * M := mul_le_mul_of_nonneg_left ih h1c_nn
      have hcM : G.leafWeight ≤ M * c := (div_le_iff₀ hc_pos).mp hM_ge2
      linarith
  apply summable_of_sum_le (fun t => mul_nonneg (G.weight_pos t).le (Nat.cast_nonneg _)) (c := M)
  intro s
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Term.depthTerms (s.sup Term.depth + 1)) ?_
    (fun t _ _ => mul_nonneg (G.weight_pos t).le (Nat.cast_nonneg _))).trans (hbound _)
  intro t ht
  exact Term.mem_depthTerms.mpr ((Finset.le_sup ht).trans (Nat.le_succ _))

/-- **Exact closed form for the weighted `K`-alive leaf count:**
Throughout `4 * G.app * G.leafWeight ≤ 1`,
`∑' t, G.weight t * aliveLeafCount t = G.leafWeight / (1 - 2 * G.app * G.totalWeight + G.delta)`. -/
theorem tsum_weight_aliveLeafCount (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' t : Term, G.weight t * (t.aliveLeafCount : ℝ) =
      G.leafWeight / (1 - 2 * G.app * G.totalWeight + G.delta) := by
  let A := ∑' t : Term, G.weight t * (t.aliveLeafCount : ℝ)
  have hA : Tendsto G.depthAliveLeaves atTop (𝓝 A) :=
    Term.tendsto_sum_depthTerms _ (G.summable_weight_aliveLeafCount critical)
  have hZ : Tendsto G.depthPartition atTop (𝓝 G.totalWeight) :=
    G.tendsto_depthPartition critical
  have hA2 : Tendsto (fun n => G.depthAliveLeaves (n + 2)) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat 2).mpr hA
  have hA1 : Tendsto (fun n => G.depthAliveLeaves (n + 1)) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat 1).mpr hA
  have hZ1 : Tendsto (fun n => G.depthPartition (n + 1)) atTop (𝓝 G.totalWeight) :=
    (tendsto_add_atTop_iff_nat 1).mpr hZ
  have hrhs : Tendsto (fun n =>
      G.leafWeight + (2 * G.app * G.depthPartition (n + 1) - G.app ^ 2 * G.k * G.depthPartition n) *
        G.depthAliveLeaves (n + 1)) atTop
      (𝓝 (G.leafWeight + (2 * G.app * G.totalWeight - G.delta) * A)) := by
    unfold delta
    exact tendsto_const_nhds.add
      (((tendsto_const_nhds.mul hZ1).sub (tendsto_const_nhds.mul hZ)).mul hA1)
  simp_rw [G.depthAliveLeaves_succ_succ] at hA2
  have heq : A = G.leafWeight + (2 * G.app * G.totalWeight - G.delta) * A :=
    tendsto_nhds_unique hA2 hrhs
  have hdenom_pos : 0 < 1 - 2 * G.app * G.totalWeight + G.delta := by
    have h2aZ : 2 * G.app * G.totalWeight ≤ 1 := by
      have hZ_le := G.totalWeight_le critical
      have := mul_le_mul_of_nonneg_left hZ_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) G.app_pos.le)
      linarith
    linarith [G.delta_pos critical]
  rw [eq_div_iff hdenom_pos.ne']
  linarith

/-- At criticality `4 * G.app * G.leafWeight = 1`, the weighted `K`-alive leaf count
equals `G.leafWeight / G.delta < ∞`. -/
theorem tsum_weight_aliveLeafCount_at_critical (critical : 4 * G.app * G.leafWeight = 1) :
    ∑' t : Term, G.weight t * (t.aliveLeafCount : ℝ) = G.leafWeight / G.delta := by
  rw [G.tsum_weight_aliveLeafCount critical.le, G.totalWeight_at_critical critical]
  ring_nf

/-- **Finite critical quotient per-leaf flow:**
Even at criticality `4 * G.app * G.leafWeight = 1` (where raw per-leaf-clock flow
diverges), the total off-diagonal per-leaf-clock semantic exit flow is finite. -/
theorem perLeaf_quotient_exit_flow_lt_top (critical : 4 * G.app * G.leafWeight ≤ 1) :
    (∑' p : Term × Term,
      open Classical in
      if (Algebra.denote p.1 : Observation.Behavior) ≠ Algebra.denote p.2 then
        ENNReal.ofReal (G.clockFlow .perLeaf p.1 p.2)
      else 0) < ∞ := by
  classical
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical
  have hrow (t : Term) :
      (∑' u : Term,
        if (Algebra.denote t : Observation.Behavior) ≠ Algebra.denote u then
          ENNReal.ofReal (G.clockFlow .perLeaf t u)
        else 0) ≤
      ENNReal.ofReal (G.infiniteMass t * (t.aliveLeafCount : ℝ)) := by
    rw [tsum_eq_sum (s := t.exitNeighbors)]
    · have hsum_eq : (∑ b ∈ t.exitNeighbors,
          if (Algebra.denote t : Observation.Behavior) ≠ Algebra.denote b then
            ENNReal.ofReal (G.clockFlow .perLeaf t b) else 0) =
          ∑ b ∈ t.exitNeighbors, ENNReal.ofReal (G.clockFlow .perLeaf t b) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hne : (Algebra.denote t : Observation.Behavior) ≠ Algebra.denote b :=
          Ne.symm (Finset.mem_filter.mp hb).2
        simp [hne]
      rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun u _ => by
        rw [G.perLeaf_clockFlow]
        exact mul_nonneg (by positivity) (G.infiniteLeafFlow_nonneg (critical := critical) t u))]
      apply ENNReal.ofReal_le_ofReal
      calc
        ∑ u ∈ t.exitNeighbors, G.clockFlow .perLeaf t u
            = ∑ u ∈ t.exitNeighbors, (t.leafCount : ℝ) * G.clockFlow .perTerm t u := by
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [G.perLeaf_clockFlow, G.perTerm_clockFlow, Term.leafCount,
                Nat.cast_add, Nat.cast_one]
        _ = (t.leafCount : ℝ) * G.termExitFlow t := by
              rw [← Finset.mul_sum]; rfl
        _ ≤ (t.leafCount : ℝ) *
              (G.infiniteMass t * ((t.exitEditCount : ℝ) / (2 * (t.leafCount : ℝ)))) :=
              mul_le_mul_of_nonneg_left (G.termExitFlow_le t) (Nat.cast_nonneg _)
        _ = G.infiniteMass t * ((t.exitEditCount : ℝ) / 2) := by
              have hL : (t.leafCount : ℝ) ≠ 0 := by positivity [t.leafCount_pos]
              field_simp [hL]
        _ ≤ G.infiniteMass t * (t.aliveLeafCount : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (div_nonneg (G.weight_pos t).le hZ_pos.le)
              have hle : (t.exitEditCount : ℝ) ≤ 2 * (t.aliveLeafCount : ℝ) := by
                exact_mod_cast t.exitEditCount_le_two_mul_aliveLeafCount
              linarith
    · intro u hu
      by_cases hne : (Algebra.denote t : Observation.Behavior) ≠ Algebra.denote u
      · have hnotmem : u ∉ t.leafNeighbors := fun hmem =>
          hu (Finset.mem_filter.mpr ⟨hmem, hne.symm⟩)
        have hnotedit : ¬ t.SingleLeafEdit u := fun he => hnotmem (Term.mem_leafNeighbors.mpr he)
        simp [hne, clockFlow, hnotedit]
      · simp [hne]
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum hrow).trans_lt ?_
  have hsum : Summable (fun t : Term => G.infiniteMass t * (t.aliveLeafCount : ℝ)) := by
    have h := (G.summable_weight_aliveLeafCount critical).div_const G.totalWeight
    exact h.congr fun t => by unfold infiniteMass; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun t : Term => G.infiniteMass t * (t.aliveLeafCount : ℝ))
    (fun t => mul_nonneg (div_nonneg (G.weight_pos t).le hZ_pos.le) (Nat.cast_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

end Hstar.Diffusion.GrammarWeights

/-! ### 5. Exact `RightCore` decomposition and critical-point term-clock collapse -/

namespace Hstar.Term

/-- Whether a term has an outermost syntactic `K`-wrapper `Term.app (Term.app .k x) y`. -/
def IsOuterKWrap : Term → Prop
  | .app (.app .k _) _ => True
  | _ => False

/-- Peel all outermost `K`-wrappers `app (app .k x) y ↦ x`, recording the discarded arguments. -/
def stripOuterK : Term → Term × List Term
  | .app (.app .k x) y =>
    let p := stripOuterK x
    (p.1, y :: p.2)
  | t => (t, [])

theorem stripOuterK_wrapLeaf_eq (t : Term) :
    Term.wrapLeaf (stripOuterK t).1 (stripOuterK t).2 = t := by
  match t with
  | .s | .k | .j => rfl
  | .app .s _ | .app .k _ | .app .j _ => rfl
  | .app (.app .s _) _ | .app (.app .j _) _ | .app (.app (.app _ _) _) _ => rfl
  | .app (.app .k x) y =>
    simp only [stripOuterK, Term.wrapLeaf, stripOuterK_wrapLeaf_eq x]

theorem stripOuterK_not_isOuterKWrap (t : Term) : ¬ (stripOuterK t).1.IsOuterKWrap := by
  match t with
  | .s | .k | .j => simp [stripOuterK, IsOuterKWrap]
  | .app .s _ | .app .k _ | .app .j _ => simp [stripOuterK, IsOuterKWrap]
  | .app (.app .s _) _ | .app (.app .j _) _ | .app (.app (.app _ _) _) _ =>
    simp [stripOuterK, IsOuterKWrap]
  | .app (.app .k x) y =>
    simpa [stripOuterK] using stripOuterK_not_isOuterKWrap x

theorem stripOuterK_leafCount_le (t : Term) : (stripOuterK t).1.leafCount ≤ t.leafCount := by
  match t with
  | .s | .k | .j => exact le_rfl
  | .app .s _ | .app .k _ | .app .j _ => exact le_rfl
  | .app (.app .s _) _ | .app (.app .j _) _ | .app (.app (.app _ _) _) _ => exact le_rfl
  | .app (.app .k x) y =>
    simp only [stripOuterK, leafCount_app]
    have h := stripOuterK_leafCount_le x
    omega

theorem stripOuterK_of_not_isOuterKWrap {r : Term} (hr : ¬ r.IsOuterKWrap) :
    stripOuterK r = (r, []) := by
  cases r with
  | s | k | j => rfl
  | app f x =>
    cases f with
    | s | k | j => rfl
    | app f1 f2 =>
      cases f1 with
      | k => exact (hr trivial).elim
      | s | j | app _ _ => rfl

theorem stripOuterK_wrapLeaf {r : Term} (hr : ¬ r.IsOuterKWrap) (us : List Term) :
    stripOuterK (Term.wrapLeaf r us) = (r, us) := by
  induction us with
  | nil => exact stripOuterK_of_not_isOuterKWrap hr
  | cons u us ih =>
    simp only [Term.wrapLeaf, stripOuterK, ih]

/-- Inner right-core predicate: no right child of any application is outer-`K`-wrapped. -/
def IsRightCoreInner : Term → Prop
  | .s | .k | .j => True
  | .app f x => IsRightCoreInner f ∧ ¬ IsOuterKWrap x ∧ IsRightCoreInner x

/-- Full right-core predicate: neither the root nor any right child is outer-`K`-wrapped. -/
def IsRightCore (r : Term) : Prop :=
  ¬ IsOuterKWrap r ∧ IsRightCoreInner r

/-- Independent `K`-wrapper lists attached to the right child of every application node of `r`. -/
def RightWrappers : Term → Type
  | .s | .k | .j => Unit
  | .app f x => RightWrappers f × List Term × RightWrappers x

/-- Independent `K`-wrapper lists at the root and every right child of `r` (`r.leafCount` lists total). -/
abbrev FullRightWrappers (r : Term) : Type := List Term × RightWrappers r

/-- Apply right-child `K`-wrappers to a term `r` without wrapping its root. -/
def applyRightWrappers : (r : Term) → RightWrappers r → Term
  | .s, () => .s
  | .k, () => .k
  | .j, () => .j
  | .app f x, (wf, us, wx) =>
    .app (applyRightWrappers f wf) (Term.wrapLeaf (applyRightWrappers x wx) us)

/-- Apply root and right-child `K`-wrappers to a term `r`. -/
def applyFullRightWrappers (r : Term) (w : FullRightWrappers r) : Term :=
  Term.wrapLeaf (applyRightWrappers r w.2) w.1

theorem applyRightWrappers_eq_k_iff (r : Term) (w : RightWrappers r) :
    applyRightWrappers r w = .k ↔ r = .k := by
  cases r with
  | s | k | j => cases w; simp [applyRightWrappers]
  | app f x => rcases w with ⟨wf, us, wx⟩; simp [applyRightWrappers]

theorem isOuterKWrap_applyRightWrappers_iff (r : Term) (w : RightWrappers r) :
    (applyRightWrappers r w).IsOuterKWrap ↔ r.IsOuterKWrap := by
  cases r with
  | s | k | j => cases w; simp [applyRightWrappers, IsOuterKWrap]
  | app f x =>
    rcases w with ⟨wf, us, wx⟩
    cases f with
    | s | k | j => cases wf; simp [applyRightWrappers, IsOuterKWrap]
    | app f1 f2 =>
      rcases wf with ⟨wf1, uf2, wf2⟩
      cases f1 with
      | k => cases wf1; simp [applyRightWrappers, IsOuterKWrap]
      | s | j => cases wf1; simp [applyRightWrappers, IsOuterKWrap]
      | app a b => rcases wf1 with ⟨wa, ub, wb⟩; simp [applyRightWrappers, IsOuterKWrap]

theorem applyRightWrappers_denote (r : Term) (w : RightWrappers r) :
    (Algebra.denote (applyRightWrappers r w) : Observation.Behavior) = Algebra.denote r := by
  induction r with
  | s | k | j => rfl
  | app f x ihf ihx =>
    rcases w with ⟨wf, us, wx⟩
    change CombinatoryAlgebra.app (Algebra.denote (applyRightWrappers f wf))
      (Algebra.denote (Term.wrapLeaf (applyRightWrappers x wx) us)) =
      CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
    rw [Term.wrapLeaf_denote, ihf wf, ihx wx]

theorem applyFullRightWrappers_denote (r : Term) (w : FullRightWrappers r) :
    (Algebra.denote (applyFullRightWrappers r w) : Observation.Behavior) = Algebra.denote r := by
  unfold applyFullRightWrappers
  rw [Term.wrapLeaf_denote, applyRightWrappers_denote]

/-- Decompose any term into an inner right-core and its right-child wrappers. -/
def toRightCoreInner (t : Term) : Σ r : Term, RightWrappers r :=
  match t with
  | .s => ⟨.s, ()⟩
  | .k => ⟨.k, ()⟩
  | .j => ⟨.j, ()⟩
  | .app f x =>
    let pf := toRightCoreInner f
    let px := toRightCoreInner (stripOuterK x).1
    ⟨.app pf.1 px.1, (pf.2, (stripOuterK x).2, px.2)⟩
termination_by t.leafCount
decreasing_by
  · simp only [leafCount_app]; have := x.leafCount_pos; omega
  · have h1 := stripOuterK_leafCount_le x
    have h2 := f.leafCount_pos
    simp only [leafCount_app]; omega

private theorem toRightCoreInner_s : toRightCoreInner .s = ⟨.s, ()⟩ := by rw [toRightCoreInner]
private theorem toRightCoreInner_k : toRightCoreInner .k = ⟨.k, ()⟩ := by rw [toRightCoreInner]
private theorem toRightCoreInner_j : toRightCoreInner .j = ⟨.j, ()⟩ := by rw [toRightCoreInner]
private theorem toRightCoreInner_app (f x : Term) :
    toRightCoreInner (.app f x) =
      ⟨.app (toRightCoreInner f).1 (toRightCoreInner (stripOuterK x).1).1,
        ((toRightCoreInner f).2, (stripOuterK x).2, (toRightCoreInner (stripOuterK x).1).2)⟩ := by
  rw [toRightCoreInner]

theorem toRightCoreInner_spec (t : Term) :
    (toRightCoreInner t).1.IsRightCoreInner ∧
      applyRightWrappers (toRightCoreInner t).1 (toRightCoreInner t).2 = t := by
  match t with
  | .s => rw [toRightCoreInner_s]; exact ⟨trivial, rfl⟩
  | .k => rw [toRightCoreInner_k]; exact ⟨trivial, rfl⟩
  | .j => rw [toRightCoreInner_j]; exact ⟨trivial, rfl⟩
  | .app f x =>
    have hf := toRightCoreInner_spec f
    have hlt : (stripOuterK x).1.leafCount < (Term.app f x).leafCount := by
      have h1 := stripOuterK_leafCount_le x
      have h2 := f.leafCount_pos
      simp only [leafCount_app]; omega
    have hx := toRightCoreInner_spec (stripOuterK x).1
    have hnot : ¬ (toRightCoreInner (stripOuterK x).1).1.IsOuterKWrap := by
      rw [← isOuterKWrap_applyRightWrappers_iff _ (toRightCoreInner (stripOuterK x).1).2, hx.2]
      exact stripOuterK_not_isOuterKWrap x
    rw [toRightCoreInner_app]
    exact ⟨⟨hf.1, hnot, hx.1⟩, by
      change Term.app _ (Term.wrapLeaf _ _) = _
      rw [hf.2, hx.2, stripOuterK_wrapLeaf_eq x]⟩
termination_by t.leafCount
decreasing_by
  · simp only [leafCount_app]; have := x.leafCount_pos; omega
  · exact hlt

theorem toRightCoreInner_applyRightWrappers {r : Term} (hr : r.IsRightCoreInner)
    (w : RightWrappers r) :
    toRightCoreInner (applyRightWrappers r w) = ⟨r, w⟩ := by
  induction r with
  | s => cases w; exact toRightCoreInner_s
  | k => cases w; exact toRightCoreInner_k
  | j => cases w; exact toRightCoreInner_j
  | app f x ihf ihx =>
    rcases hr with ⟨hrf, hnotx, hrx⟩
    rcases w with ⟨wf, us, wx⟩
    have hnot' : ¬ (applyRightWrappers x wx).IsOuterKWrap := by
      rw [isOuterKWrap_applyRightWrappers_iff]; exact hnotx
    rw [applyRightWrappers, toRightCoreInner_app, stripOuterK_wrapLeaf hnot' us,
      ihf hrf wf, ihx hrx wx]

/-- Exact bijection decomposing every raw SKJ term into a same-behavior right-core `r`
and `r.leafCount` independent `K`-wrapper lists. -/
def rightCoreEquiv : Term ≃ Σ r : {r : Term // r.IsRightCore}, FullRightWrappers r.1 where
  toFun t :=
    let p0 := stripOuterK t
    let p := toRightCoreInner p0.1
    have hr : p.1.IsRightCore := by
      refine ⟨?_, (toRightCoreInner_spec p0.1).1⟩
      rw [← isOuterKWrap_applyRightWrappers_iff p.1 p.2, (toRightCoreInner_spec p0.1).2]
      exact stripOuterK_not_isOuterKWrap t
    ⟨⟨p.1, hr⟩, (p0.2, p.2)⟩
  invFun q := applyFullRightWrappers q.1.1 q.2
  left_inv t := by
    dsimp only [applyFullRightWrappers]
    rw [(toRightCoreInner_spec (stripOuterK t).1).2, stripOuterK_wrapLeaf_eq t]
  right_inv q := by
    rcases q with ⟨⟨r, ⟨hnot, hinner⟩⟩, ⟨us, w⟩⟩
    have hnot' : ¬ (applyRightWrappers r w).IsOuterKWrap := by
      rw [isOuterKWrap_applyRightWrappers_iff]; exact hnot
    dsimp only [applyFullRightWrappers]
    have h1 : stripOuterK (Term.wrapLeaf (applyRightWrappers r w) us) =
        (applyRightWrappers r w, us) := stripOuterK_wrapLeaf hnot' us
    have h2 : toRightCoreInner (applyRightWrappers r w) = ⟨r, w⟩ :=
      toRightCoreInner_applyRightWrappers hinner w
    have hfst : (toRightCoreInner (stripOuterK (Term.wrapLeaf (applyRightWrappers r w) us)).1).1 = r := by
      rw [h1, h2]
    refine Sigma.ext (Subtype.ext hfst) ?_
    dsimp only
    rw [h1]
    generalize (applyRightWrappers r w).toRightCoreInner = p at h2 ⊢
    subst h2
    rfl

/-- Total leaves inside a list of dead `K`-wrapper arguments. -/
def listDeadLeaves : List Term → ℕ
  | [] => 0
  | u :: us => u.leafCount + listDeadLeaves us

theorem aliveLeafCount_wrapLeaf (x : Term) (us : List Term) :
    (Term.wrapLeaf x us).aliveLeafCount = x.aliveLeafCount + us.length := by
  induction us with
  | nil => simp [Term.wrapLeaf]
  | cons u us ih =>
    simp only [Term.wrapLeaf, aliveLeafCount_app_k_app, ih, List.length_cons]
    omega

theorem leafCount_wrapLeaf (x : Term) (us : List Term) :
    (Term.wrapLeaf x us).leafCount = x.leafCount + us.length + listDeadLeaves us := by
  induction us with
  | nil => simp [Term.wrapLeaf, listDeadLeaves]
  | cons u us ih =>
    simp only [Term.wrapLeaf, leafCount_app, leafCount_k, ih, List.length_cons, listDeadLeaves]
    omega

/-- Fixed-length tuple of wrapper lists, with recursion on the second index for cast-free append/split. -/
inductive ListTuple : ℕ → Type
  | nil : ListTuple 0
  | cons {n : ℕ} (hd : List Term) (tl : ListTuple n) : ListTuple (n + 1)

/-- Concatenate two `ListTuple`s (recursing on the second length, so `m + 0 = m` and
`m + (n + 1) = (m + n) + 1` hold definitionally). -/
def ListTuple.append {m : ℕ} : {n : ℕ} → ListTuple m → ListTuple n → ListTuple (m + n)
  | 0, xs, .nil => xs
  | _ + 1, xs, .cons y ys => .cons y (xs.append ys)

/-- Split a `ListTuple (m + n)` into its two components (cast-free). -/
def ListTuple.split (m : ℕ) : (n : ℕ) → ListTuple (m + n) → ListTuple m × ListTuple n
  | 0, v => (v, .nil)
  | n + 1, .cons y v =>
    let p := ListTuple.split m n v
    (p.1, .cons y p.2)

theorem ListTuple.split_append {m n : ℕ} (xs : ListTuple m) (ys : ListTuple n) :
    ListTuple.split m n (xs.append ys) = (xs, ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [ListTuple.append, ListTuple.split, ih]

theorem ListTuple.append_split {m n : ℕ} (v : ListTuple (m + n)) :
    (ListTuple.split m n v).1.append (ListTuple.split m n v).2 = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases v with
    | cons y v => simp [ListTuple.split, ListTuple.append, ih v]

/-- Sum a real-valued function over all entries of a `ListTuple`. -/
def ListTuple.sum (f : List Term → ℝ) : {n : ℕ} → ListTuple n → ℝ
  | _, .nil => 0
  | _, .cons x xs => f x + ListTuple.sum f xs

@[simp] theorem ListTuple.sum_nil (f : List Term → ℝ) : ListTuple.sum f .nil = 0 := rfl
@[simp] theorem ListTuple.sum_cons (f : List Term → ℝ) {n : ℕ} (x : List Term) (xs : ListTuple n) :
    ListTuple.sum f (.cons x xs) = f x + ListTuple.sum f xs := rfl

theorem ListTuple.sum_append (f : List Term → ℝ) {m n : ℕ} (xs : ListTuple m) (ys : ListTuple n) :
    ListTuple.sum f (xs.append ys) = ListTuple.sum f xs + ListTuple.sum f ys := by
  induction ys with
  | nil => simp [ListTuple.append]
  | cons y ys ih => simp only [ListTuple.append, ListTuple.sum_cons, ih]; ring

/-- Product of a real-valued function over all entries of a `ListTuple`. -/
def ListTuple.prod (f : List Term → ℝ) : {n : ℕ} → ListTuple n → ℝ
  | _, .nil => 1
  | _, .cons x xs => f x * ListTuple.prod f xs

@[simp] theorem ListTuple.prod_nil (f : List Term → ℝ) : ListTuple.prod f .nil = 1 := rfl
@[simp] theorem ListTuple.prod_cons (f : List Term → ℝ) {n : ℕ} (x : List Term) (xs : ListTuple n) :
    ListTuple.prod f (.cons x xs) = f x * ListTuple.prod f xs := rfl

theorem ListTuple.prod_append (f : List Term → ℝ) {m n : ℕ} (xs : ListTuple m) (ys : ListTuple n) :
    ListTuple.prod f (xs.append ys) = ListTuple.prod f xs * ListTuple.prod f ys := by
  induction ys with
  | nil => simp [ListTuple.append]
  | cons y ys ih => simp only [ListTuple.append, ListTuple.prod_cons, ih]; ring

/-- Flatten `RightWrappers r` into a `ListTuple r.appCount`. -/
def rightWrappersToTuple : (r : Term) → RightWrappers r → ListTuple r.appCount
  | .s, () => .nil
  | .k, () => .nil
  | .j, () => .nil
  | .app f x, (wf, us, wx) =>
    .cons us ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx))

/-- Inverse of `rightWrappersToTuple`. -/
def tupleToRightWrappers : (r : Term) → ListTuple r.appCount → RightWrappers r
  | .s, _ => ()
  | .k, _ => ()
  | .j, _ => ()
  | .app f x, .cons us rest =>
    let p := ListTuple.split f.appCount x.appCount rest
    (tupleToRightWrappers f p.1, us, tupleToRightWrappers x p.2)

theorem tupleToRightWrappers_rightWrappersToTuple (r : Term) (w : RightWrappers r) :
    tupleToRightWrappers r (rightWrappersToTuple r w) = w := by
  induction r with
  | s | k | j => cases w; rfl
  | app f x ihf ihx =>
    rcases w with ⟨wf, us, wx⟩
    change (tupleToRightWrappers f (ListTuple.split f.appCount x.appCount
        ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx))).1, us,
      tupleToRightWrappers x (ListTuple.split f.appCount x.appCount
        ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx))).2) = (wf, us, wx)
    rw [ListTuple.split_append, ihf, ihx]

theorem rightWrappersToTuple_tupleToRightWrappers (r : Term) (v : ListTuple r.appCount) :
    rightWrappersToTuple r (tupleToRightWrappers r v) = v := by
  induction r with
  | s | k | j => cases v; rfl
  | app f x ihf ihx =>
    cases v with
    | cons us rest =>
      change ListTuple.cons us
        ((rightWrappersToTuple f (tupleToRightWrappers f (ListTuple.split f.appCount x.appCount rest).1)).append
         (rightWrappersToTuple x (tupleToRightWrappers x (ListTuple.split f.appCount x.appCount rest).2))) =
        ListTuple.cons us rest
      rw [ihf, ihx, ListTuple.append_split]

/-- Equivalence between `FullRightWrappers r` and `ListTuple r.leafCount`. -/
def fullRightWrappersEquiv (r : Term) : FullRightWrappers r ≃ ListTuple r.leafCount where
  toFun w := .cons w.1 (rightWrappersToTuple r w.2)
  invFun v := match v with
    | .cons us rest => (us, tupleToRightWrappers r rest)
  left_inv w := by
    rcases w with ⟨us, w⟩
    simp [tupleToRightWrappers_rightWrappersToTuple]
  right_inv v := by
    cases v with
    | cons us rest =>
      change ListTuple.cons us (rightWrappersToTuple r (tupleToRightWrappers r rest)) =
        ListTuple.cons us rest
      rw [rightWrappersToTuple_tupleToRightWrappers]

theorem aliveLeafCount_applyRightWrappers_le (r : Term) (w : RightWrappers r) :
    ((applyRightWrappers r w).aliveLeafCount : ℝ) ≤
      (r.leafCount : ℝ) + ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple r w) := by
  induction r with
  | s | k | j =>
    cases w
    simp only [applyRightWrappers, rightWrappersToTuple, aliveLeafCount, leafCount, appCount,
      ListTuple.sum_nil]
    norm_num
  | app f x ihf ihx =>
    rcases w with ⟨wf, us, wx⟩
    have h1 : ((applyRightWrappers (.app f x) (wf, us, wx)).aliveLeafCount : ℝ) ≤
        ((applyRightWrappers f wf).aliveLeafCount : ℝ) +
          ((Term.wrapLeaf (applyRightWrappers x wx) us).aliveLeafCount : ℝ) := by
      exact_mod_cast aliveLeafCount_app_le (applyRightWrappers f wf)
        (Term.wrapLeaf (applyRightWrappers x wx) us)
    have h2 : ((Term.wrapLeaf (applyRightWrappers x wx) us).aliveLeafCount : ℝ) =
        ((applyRightWrappers x wx).aliveLeafCount : ℝ) + (us.length : ℝ) := by
      exact_mod_cast aliveLeafCount_wrapLeaf (applyRightWrappers x wx) us
    have hsum : ListTuple.sum (fun us => (us.length : ℝ))
        (rightWrappersToTuple (.app f x) (wf, us, wx)) =
        (us.length : ℝ) +
          ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple f wf) +
          ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple x wx) := by
      change (us.length : ℝ) + ListTuple.sum (fun us => (us.length : ℝ))
        ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx)) = _
      rw [ListTuple.sum_append, add_assoc]
    rw [hsum, leafCount_app, Nat.cast_add]
    linarith [ihf wf, ihx wx]

theorem aliveLeafCount_applyFullRightWrappers_le (r : Term) (w : FullRightWrappers r) :
    ((applyFullRightWrappers r w).aliveLeafCount : ℝ) ≤
      (r.leafCount : ℝ) + ListTuple.sum (fun us => (us.length : ℝ)) (fullRightWrappersEquiv r w) := by
  rcases w with ⟨us, w⟩
  unfold applyFullRightWrappers
  have h1 : ((Term.wrapLeaf (applyRightWrappers r w) us).aliveLeafCount : ℝ) =
      ((applyRightWrappers r w).aliveLeafCount : ℝ) + (us.length : ℝ) := by
    exact_mod_cast aliveLeafCount_wrapLeaf (applyRightWrappers r w) us
  change ((Term.wrapLeaf (applyRightWrappers r w) us).aliveLeafCount : ℝ) ≤
    (r.leafCount : ℝ) + ListTuple.sum (fun us => (us.length : ℝ)) (.cons us (rightWrappersToTuple r w))
  rw [ListTuple.sum_cons]
  linarith [aliveLeafCount_applyRightWrappers_le r w]

theorem leafCount_applyRightWrappers (r : Term) (w : RightWrappers r) :
    ((applyRightWrappers r w).leafCount : ℝ) =
      (r.leafCount : ℝ) +
        ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple r w) +
        ListTuple.sum (fun us => (listDeadLeaves us : ℝ)) (rightWrappersToTuple r w) := by
  induction r with
  | s | k | j =>
    cases w
    simp only [applyRightWrappers, rightWrappersToTuple, leafCount, appCount, ListTuple.sum_nil]
    norm_num
  | app f x ihf ihx =>
    rcases w with ⟨wf, us, wx⟩
    have h1 : ((Term.wrapLeaf (applyRightWrappers x wx) us).leafCount : ℝ) =
        ((applyRightWrappers x wx).leafCount : ℝ) + (us.length : ℝ) + (listDeadLeaves us : ℝ) := by
      exact_mod_cast leafCount_wrapLeaf (applyRightWrappers x wx) us
    have hsum1 : ListTuple.sum (fun us => (us.length : ℝ))
        (rightWrappersToTuple (.app f x) (wf, us, wx)) =
        (us.length : ℝ) +
          ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple f wf) +
          ListTuple.sum (fun us => (us.length : ℝ)) (rightWrappersToTuple x wx) := by
      change (us.length : ℝ) + ListTuple.sum (fun us => (us.length : ℝ))
        ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx)) = _
      rw [ListTuple.sum_append, add_assoc]
    have hsum2 : ListTuple.sum (fun us => (listDeadLeaves us : ℝ))
        (rightWrappersToTuple (.app f x) (wf, us, wx)) =
        (listDeadLeaves us : ℝ) +
          ListTuple.sum (fun us => (listDeadLeaves us : ℝ)) (rightWrappersToTuple f wf) +
          ListTuple.sum (fun us => (listDeadLeaves us : ℝ)) (rightWrappersToTuple x wx) := by
      change (listDeadLeaves us : ℝ) + ListTuple.sum (fun us => (listDeadLeaves us : ℝ))
        ((rightWrappersToTuple f wf).append (rightWrappersToTuple x wx)) = _
      rw [ListTuple.sum_append, add_assoc]
    rw [hsum1, hsum2]
    simp only [applyRightWrappers, leafCount_app, Nat.cast_add, h1, ihf wf, ihx wx]
    ring

theorem leafCount_applyFullRightWrappers (r : Term) (w : FullRightWrappers r) :
    ((applyFullRightWrappers r w).leafCount : ℝ) =
      (r.leafCount : ℝ) +
        ListTuple.sum (fun us => (us.length : ℝ)) (fullRightWrappersEquiv r w) +
        ListTuple.sum (fun us => (listDeadLeaves us : ℝ)) (fullRightWrappersEquiv r w) := by
  rcases w with ⟨us, w⟩
  unfold applyFullRightWrappers
  have h1 : ((Term.wrapLeaf (applyRightWrappers r w) us).leafCount : ℝ) =
      ((applyRightWrappers r w).leafCount : ℝ) + (us.length : ℝ) + (listDeadLeaves us : ℝ) := by
    exact_mod_cast leafCount_wrapLeaf (applyRightWrappers r w) us
  change ((Term.wrapLeaf (applyRightWrappers r w) us).leafCount : ℝ) =
    (r.leafCount : ℝ) +
      ListTuple.sum (fun us => (us.length : ℝ)) (.cons us (rightWrappersToTuple r w)) +
      ListTuple.sum (fun us => (listDeadLeaves us : ℝ)) (.cons us (rightWrappersToTuple r w))
  simp only [ListTuple.sum_cons, h1, leafCount_applyRightWrappers r w]
  ring

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

/-! ### 5B. Product-sum Chebyshev and critical-point term-clock collapse -/

theorem weight_applyRightWrappers (r : Term) (w : Term.RightWrappers r) :
    G.weight (Term.applyRightWrappers r w) =
      G.weight r * Term.ListTuple.prod G.listWeight (Term.rightWrappersToTuple r w) := by
  induction r with
  | s | k | j =>
    cases w
    simp only [Term.applyRightWrappers, Term.rightWrappersToTuple, Term.appCount,
      Term.ListTuple.prod_nil, mul_one]
  | app f x ihf ihx =>
    rcases w with ⟨wf, us, wx⟩
    have hprod : Term.ListTuple.prod G.listWeight (Term.rightWrappersToTuple (.app f x) (wf, us, wx)) =
        G.listWeight us *
          Term.ListTuple.prod G.listWeight (Term.rightWrappersToTuple f wf) *
          Term.ListTuple.prod G.listWeight (Term.rightWrappersToTuple x wx) := by
      change G.listWeight us * Term.ListTuple.prod G.listWeight
        ((Term.rightWrappersToTuple f wf).append (Term.rightWrappersToTuple x wx)) = _
      rw [Term.ListTuple.prod_append, mul_assoc]
    rw [hprod]
    simp only [Term.applyRightWrappers, weight, G.weight_wrapLeaf, ihf wf, ihx wx]
    ring

theorem weight_applyFullRightWrappers (r : Term) (w : Term.FullRightWrappers r) :
    G.weight (Term.applyFullRightWrappers r w) =
      G.weight r * Term.ListTuple.prod G.listWeight (Term.fullRightWrappersEquiv r w) := by
  rcases w with ⟨us, w⟩
  unfold Term.applyFullRightWrappers
  rw [G.weight_wrapLeaf, G.weight_applyRightWrappers]
  change G.weight r * Term.ListTuple.prod G.listWeight (Term.rightWrappersToTuple r w) * G.listWeight us =
    G.weight r * Term.ListTuple.prod G.listWeight (.cons us (Term.rightWrappersToTuple r w))
  rw [Term.ListTuple.prod_cons]
  ring

/-- Normalized probability distribution on neutral `K`-wrapper lists `us : List Term`. -/
noncomputable def listProb (us : List Term) : ℝ := (1 - G.delta) * G.listWeight us

theorem listProb_pos (critical : 4 * G.app * G.leafWeight ≤ 1) (us : List Term) :
    0 < G.listProb us :=
  mul_pos (G.one_sub_delta_pos critical) (G.listWeight_pos us)

private def listConsLengthEquiv (n : ℕ) :
    ((List.length : List Term → ℕ) ⁻¹' {n + 1}) ≃
      Term × ((List.length : List Term → ℕ) ⁻¹' {n}) where
  toFun p := match p with
    | ⟨u :: us, h⟩ => (u, ⟨us, Nat.succ.inj h⟩)
  invFun q := ⟨q.1 :: q.2.1, congrArg Nat.succ q.2.2⟩
  left_inv p := by
    rcases p with ⟨_ | ⟨u, us⟩, h⟩
    · simp at h
    · rfl
  right_inv q := by
    rcases q with ⟨u, ⟨us, h⟩⟩
    rfl

private theorem tsum_ofReal_listWeight_length (critical : 4 * G.app * G.leafWeight ≤ 1) (n : ℕ) :
    ∑' p : (List.length : List Term → ℕ) ⁻¹' {n}, ENNReal.ofReal (G.listWeight p.1) =
      ENNReal.ofReal (G.delta ^ n) := by
  induction n with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : (List.length : List Term → ℕ) ⁻¹' {0})]
    · simp [listWeight]
    · intro p hp
      exact (hp (Subtype.ext (List.eq_nil_of_length_eq_zero p.2))).elim
  | succ n ih =>
    have hstep : ∑' u : Term, ENNReal.ofReal (G.app ^ 2 * G.k * G.weight u) =
        ENNReal.ofReal G.delta := by
      have hnn : ∀ u : Term, 0 ≤ G.app ^ 2 * G.k * G.weight u := fun u =>
        mul_nonneg (mul_nonneg (sq_nonneg _) G.k_pos.le) (G.weight_pos u).le
      have hsum : Summable (fun u : Term => G.app ^ 2 * G.k * G.weight u) :=
        (G.summable_weight critical).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left]
      rfl
    have heq : ∑' p : (List.length : List Term → ℕ) ⁻¹' {n + 1}, ENNReal.ofReal (G.listWeight p.1) =
        ∑' q : Term × ((List.length : List Term → ℕ) ⁻¹' {n}),
          ENNReal.ofReal (G.app ^ 2 * G.k * G.weight q.1) * ENNReal.ofReal (G.listWeight q.2.1) := by
      rw [← (listConsLengthEquiv n).tsum_eq]
      apply tsum_congr
      intro p
      rcases p with ⟨_ | ⟨u, us⟩, h⟩
      · simp at h
      · simp only [listConsLengthEquiv, Equiv.coe_fn_mk, listWeight]
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) G.k_pos.le) (G.weight_pos u).le)]
    rw [heq, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, hstep, ← ENNReal.ofReal_mul (G.delta_pos critical).le, pow_succ']

private theorem tsum_ofReal_listWeight (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' us : List Term, ENNReal.ofReal (G.listWeight us) = ENNReal.ofReal ((1 - G.delta)⁻¹) := by
  rw [← ENNReal.tsum_fiberwise (fun us : List Term => ENNReal.ofReal (G.listWeight us)) List.length]
  simp_rw [G.tsum_ofReal_listWeight_length critical]
  have hgeom : Summable (fun n : ℕ => G.delta ^ n) :=
    summable_geometric_of_lt_one (G.delta_pos critical).le (G.delta_lt_one critical)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (G.delta_pos critical).le n) hgeom,
      tsum_geometric_of_lt_one (G.delta_pos critical).le (G.delta_lt_one critical)]

theorem summable_listProb (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable G.listProb := by
  have hsum : ∑' us : List Term, ENNReal.ofReal (G.listProb us) ≠ ∞ := by
    unfold listProb
    simp_rw [ENNReal.ofReal_mul (G.one_sub_delta_pos critical).le, ENNReal.tsum_mul_left,
      G.tsum_ofReal_listWeight critical, ← ENNReal.ofReal_mul (G.one_sub_delta_pos critical).le,
      mul_inv_cancel₀ (G.one_sub_delta_pos critical).ne', ENNReal.ofReal_one]
    exact ENNReal.one_ne_top
  exact (ENNReal.summable_toReal hsum).congr fun us =>
    ENNReal.toReal_ofReal (G.listProb_pos critical us).le

theorem tsum_listProb (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' us : List Term, G.listProb us = 1 := by
  have henn : ENNReal.ofReal (∑' us : List Term, G.listProb us) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun us => (G.listProb_pos critical us).le)
      (G.summable_listProb critical)]
    unfold listProb
    simp_rw [ENNReal.ofReal_mul (G.one_sub_delta_pos critical).le, ENNReal.tsum_mul_left,
      G.tsum_ofReal_listWeight critical, ← ENNReal.ofReal_mul (G.one_sub_delta_pos critical).le,
      mul_inv_cancel₀ (G.one_sub_delta_pos critical).ne']
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun us => (G.listProb_pos critical us).le)
    zero_le_one).mp henn

private theorem summable_listProb_mul_length (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun us : List Term => G.listProb us * (us.length : ℝ)) ∧
    ∑' us : List Term, G.listProb us * (us.length : ℝ) ≤ 2 := by
  have h2d_lt : 2 * G.delta < 1 := by linarith [G.delta_lt_one_eighth critical]
  have h2d_nn : 0 ≤ 2 * G.delta := by linarith [G.delta_pos critical]
  have hgeom : Summable (fun n : ℕ => (2 * G.delta) ^ n) :=
    summable_geometric_of_lt_one h2d_nn h2d_lt
  have hnat_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  have henn : ∑' us : List Term, ENNReal.ofReal (G.listProb us * (us.length : ℝ)) ≤
      ENNReal.ofReal 2 := by
    rw [← ENNReal.tsum_fiberwise
      (fun us : List Term => ENNReal.ofReal (G.listProb us * (us.length : ℝ))) List.length]
    have hfiber (n : ℕ) :
        ∑' p : (List.length : List Term → ℕ) ⁻¹' {n},
          ENNReal.ofReal (G.listProb p.1 * (p.1.length : ℝ)) =
        ENNReal.ofReal ((1 - G.delta) * (n : ℝ) * G.delta ^ n) := by
      have hcongr : ∀ p : (List.length : List Term → ℕ) ⁻¹' {n},
          ENNReal.ofReal (G.listProb p.1 * (p.1.length : ℝ)) =
          ENNReal.ofReal ((1 - G.delta) * (n : ℝ)) * ENNReal.ofReal (G.listWeight p.1) := by
        intro p
        have hp : p.1.length = n := p.2
        rw [hp, listProb, ← ENNReal.ofReal_mul (mul_nonneg (G.one_sub_delta_pos critical).le
          (Nat.cast_nonneg _))]
        congr 1; ring
      simp_rw [hcongr, ENNReal.tsum_mul_left, G.tsum_ofReal_listWeight_length critical n,
        ← ENNReal.ofReal_mul (mul_nonneg (G.one_sub_delta_pos critical).le (Nat.cast_nonneg _))]
    simp_rw [hfiber]
    calc
      ∑' n : ℕ, ENNReal.ofReal ((1 - G.delta) * (n : ℝ) * G.delta ^ n)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((2 * G.delta) ^ n) := by
            refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
            have h1 : 1 - G.delta ≤ 1 := by linarith [G.delta_pos critical]
            have h2 : (1 - G.delta) * (n : ℝ) ≤ (2 : ℝ) ^ n :=
              (mul_le_of_le_one_left (Nat.cast_nonneg _) h1).trans (hnat_le_two_pow n)
            calc
              (1 - G.delta) * (n : ℝ) * G.delta ^ n
                  ≤ (2 : ℝ) ^ n * G.delta ^ n :=
                    mul_le_mul_of_nonneg_right h2 (pow_nonneg (G.delta_pos critical).le n)
              _ = (2 * G.delta) ^ n := (mul_pow 2 G.delta n).symm
      _ = ENNReal.ofReal ((1 - 2 * G.delta)⁻¹) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg h2d_nn n) hgeom,
              tsum_geometric_of_lt_one h2d_nn h2d_lt]
      _ ≤ ENNReal.ofReal 2 := by
            apply ENNReal.ofReal_le_ofReal
            rw [inv_le_comm₀ (by linarith) (by norm_num)]
            linarith [G.delta_lt_one_eighth critical]
  have hsum : Summable (fun us : List Term => G.listProb us * (us.length : ℝ)) :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn)).congr fun us =>
      ENNReal.toReal_ofReal (mul_nonneg (G.listProb_pos critical us).le (Nat.cast_nonneg _))
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun us => mul_nonneg (G.listProb_pos critical us).le (Nat.cast_nonneg _)) hsum] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp henn

/-- Product probability on `Term.ListTuple m`. -/
noncomputable def tupleProb {m : ℕ} (v : Term.ListTuple m) : ℝ :=
  Term.ListTuple.prod G.listProb v

theorem tupleProb_pos (critical : 4 * G.app * G.leafWeight ≤ 1) {m : ℕ} (v : Term.ListTuple m) :
    0 < G.tupleProb v := by
  induction v with
  | nil => exact zero_lt_one
  | cons x xs ih => exact mul_pos (G.listProb_pos critical x) ih

private def listTupleConsEquiv (n : ℕ) :
    Term.ListTuple (n + 1) ≃ List Term × Term.ListTuple n where
  toFun v := match v with | .cons x xs => (x, xs)
  invFun p := .cons p.1 p.2
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨x, xs⟩; rfl

private theorem listTuple_sum_nonneg {f : List Term → ℝ} (hf : ∀ u, 0 ≤ f u)
    {m : ℕ} (v : Term.ListTuple m) : 0 ≤ Term.ListTuple.sum f v := by
  induction v with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (hf x) ih

private theorem listTuple_sum_le_sum {f g : List Term → ℝ} (hfg : ∀ u, f u ≤ g u)
    {m : ℕ} (v : Term.ListTuple m) : Term.ListTuple.sum f v ≤ Term.ListTuple.sum g v := by
  induction v with
  | nil => exact le_rfl
  | cons x xs ih => exact add_le_add (hfg x) ih

private theorem listTuple_sum_sub_const (f : List Term → ℝ) (c : ℝ)
    {m : ℕ} (v : Term.ListTuple m) :
    Term.ListTuple.sum (fun u => f u - c) v = Term.ListTuple.sum f v - (m : ℝ) * c := by
  induction v with
  | nil => simp
  | @cons k x xs ih =>
    simp only [Term.ListTuple.sum_cons, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem listTuple_sum_abs_le {g : List Term → ℝ} {N : ℝ} (hbound : ∀ u, |g u| ≤ N)
    {m : ℕ} (v : Term.ListTuple m) : |Term.ListTuple.sum g v| ≤ (m : ℝ) * N := by
  induction v with
  | nil => simp
  | @cons k x xs ih =>
    rw [Term.ListTuple.sum_cons, Nat.cast_add, Nat.cast_one]
    calc
      |g x + Term.ListTuple.sum g xs| ≤ |g x| + |Term.ListTuple.sum g xs| := abs_add_le _ _
      _ ≤ N + (k : ℝ) * N := add_le_add (hbound x) ih
      _ = ((k : ℝ) + 1) * N := by ring

private theorem prod_tsum_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hg : Summable g) (hfg : Summable (fun p : α × β => f p.1 * g p.2)) :
    ∑' p : α × β, f p.1 * g p.2 = (∑' a, f a) * (∑' b, g b) := by
  rw [hfg.tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left, tsum_mul_right]

private theorem summable_and_tsum_tupleProb (critical : 4 * G.app * G.leafWeight ≤ 1) (m : ℕ) :
    Summable (G.tupleProb (m := m)) ∧ ∑' v : Term.ListTuple m, G.tupleProb v = 1 := by
  induction m with
  | zero =>
    have huniq : ∀ v : Term.ListTuple 0, v = .nil := fun v => by cases v; rfl
    refine ⟨summable_of_ne_finset_zero (s := {.nil}) (fun v hv => by simp [huniq v] at hv), ?_⟩
    rw [tsum_eq_single Term.ListTuple.nil (fun v hv => (hv (huniq v)).elim)]
    rfl
  | succ n ih =>
    have hprod : Summable (fun p : List Term × Term.ListTuple n => G.listProb p.1 * G.tupleProb p.2) :=
      (G.summable_listProb critical).mul_of_nonneg ih.1
        (fun u => (G.listProb_pos critical u).le) (fun v => (G.tupleProb_pos critical v).le)
    have hsum : Summable (G.tupleProb (m := n + 1)) := by
      have h := hprod.comp_injective (listTupleConsEquiv n).injective
      refine h.congr fun v => ?_
      cases v; rfl
    refine ⟨hsum, ?_⟩
    rw [← (listTupleConsEquiv n).symm.tsum_eq]
    have htsum : ∑' p : List Term × Term.ListTuple n, G.listProb p.1 * G.tupleProb p.2 =
        (∑' u : List Term, G.listProb u) * (∑' v : Term.ListTuple n, G.tupleProb v) :=
      prod_tsum_mul ih.1 hprod
    change ∑' p : List Term × Term.ListTuple n, G.listProb p.1 * G.tupleProb p.2 = 1
    rw [htsum, G.tsum_listProb critical, ih.2, mul_one]

private theorem summable_and_tsum_tupleProb_mul_sum (critical : 4 * G.app * G.leafWeight ≤ 1)
    {h : List Term → ℝ} (hnn : ∀ u, 0 ≤ h u)
    (hsum_h : Summable (fun u => G.listProb u * h u)) (m : ℕ) :
    Summable (fun v : Term.ListTuple m => G.tupleProb v * Term.ListTuple.sum h v) ∧
    ∑' v : Term.ListTuple m, G.tupleProb v * Term.ListTuple.sum h v =
      (m : ℝ) * ∑' u : List Term, G.listProb u * h u := by
  induction m with
  | zero =>
    have hzero : ∀ v : Term.ListTuple 0, G.tupleProb v * Term.ListTuple.sum h v = 0 := fun v => by
      cases v; simp [Term.ListTuple.sum_nil]
    simp [hzero, summable_zero]
  | succ n ih =>
    have h1 : Summable (fun p : List Term × Term.ListTuple n =>
        (G.listProb p.1 * h p.1) * G.tupleProb p.2) :=
      hsum_h.mul_of_nonneg (G.summable_and_tsum_tupleProb critical n).1
        (fun u => mul_nonneg (G.listProb_pos critical u).le (hnn u))
        (fun v => (G.tupleProb_pos critical v).le)
    have h2 : Summable (fun p : List Term × Term.ListTuple n =>
        G.listProb p.1 * (G.tupleProb p.2 * Term.ListTuple.sum h p.2)) :=
      (G.summable_listProb critical).mul_of_nonneg ih.1
        (fun u => (G.listProb_pos critical u).le)
        (fun v => mul_nonneg (G.tupleProb_pos critical v).le (listTuple_sum_nonneg hnn v))
    have hadd : Summable (fun p : List Term × Term.ListTuple n =>
        G.tupleProb (.cons p.1 p.2) * Term.ListTuple.sum h (.cons p.1 p.2)) :=
      (h1.add h2).congr fun ⟨u, v⟩ => by
        simp only [tupleProb, Term.ListTuple.prod_cons, Term.ListTuple.sum_cons]; ring
    have hsum : Summable (fun v : Term.ListTuple (n + 1) => G.tupleProb v * Term.ListTuple.sum h v) :=
      (hadd.comp_injective (listTupleConsEquiv n).injective).congr fun v => by cases v; rfl
    refine ⟨hsum, ?_⟩
    rw [← (listTupleConsEquiv n).symm.tsum_eq]
    have heq : (fun p : List Term × Term.ListTuple n =>
        G.tupleProb ((listTupleConsEquiv n).symm p) *
          Term.ListTuple.sum h ((listTupleConsEquiv n).symm p)) =
      fun p => (G.listProb p.1 * h p.1) * G.tupleProb p.2 +
        G.listProb p.1 * (G.tupleProb p.2 * Term.ListTuple.sum h p.2) := by
      ext ⟨u, v⟩
      simp only [listTupleConsEquiv, Equiv.coe_fn_symm_mk, tupleProb, Term.ListTuple.prod_cons,
        Term.ListTuple.sum_cons]
      ring
    rw [heq, h1.tsum_add h2]
    have ht1 : ∑' p : List Term × Term.ListTuple n, (G.listProb p.1 * h p.1) * G.tupleProb p.2 =
        (∑' u, G.listProb u * h u) * (∑' v : Term.ListTuple n, G.tupleProb v) :=
      prod_tsum_mul (f := fun u => G.listProb u * h u) (g := G.tupleProb)
        (G.summable_and_tsum_tupleProb critical n).1 h1
    have ht2 : ∑' p : List Term × Term.ListTuple n,
        G.listProb p.1 * (G.tupleProb p.2 * Term.ListTuple.sum h p.2) =
        (∑' u, G.listProb u) * (∑' v : Term.ListTuple n, G.tupleProb v * Term.ListTuple.sum h v) :=
      prod_tsum_mul (f := G.listProb) (g := fun v => G.tupleProb v * Term.ListTuple.sum h v) ih.1 h2
    rw [ht1, ht2, (G.summable_and_tsum_tupleProb critical n).2, G.tsum_listProb critical, ih.2,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The number of leaves added at one neutral wrapper site has finite mean
under strict subcriticality. Each list is encoded injectively as a wrapped
single leaf, so the raw first leaf moment bounds the list moment. -/
theorem summable_listProb_mul_addedLeaves (subcritical : 4 * G.app * G.leafWeight < 1) :
    Summable (fun us : List Term => G.listProb us * (us.length + Term.listDeadLeaves us : ℕ)) := by
  have hinj : Function.Injective (Term.wrapLeaf .s) := by
    intro us vs heq
    have hs : ¬ Term.s.IsOuterKWrap := by simp [Term.IsOuterKWrap]
    simpa only [Term.stripOuterK_wrapLeaf hs] using congrArg (fun t => (Term.stripOuterK t).2) heq
  have hsum := ((G.summable_weightedLeaves subcritical).comp_injective hinj).mul_left
    ((1 - G.delta) / G.weight .s)
  refine Summable.of_nonneg_of_le (fun us => ?_) (fun us => ?_) hsum
  · exact mul_nonneg (G.listProb_pos subcritical.le us).le (Nat.cast_nonneg _)
  · change G.listProb us * (us.length + Term.listDeadLeaves us : ℕ) ≤
      ((1 - G.delta) / G.weight .s) * G.weightedLeaves (Term.wrapLeaf .s us)
    have hweight : ((1 - G.delta) / G.weight .s) * G.weight (Term.wrapLeaf .s us) =
        G.listProb us := by
      rw [G.weight_wrapLeaf, ← mul_assoc, div_mul_cancel₀ _ (G.weight_pos .s).ne', listProb]
    have weighted (t : Term) : G.weightedLeaves t = G.weight t * (t.leafCount : ℝ) := by
      simp [weightedLeaves, Term.leafCount]
    rw [weighted, ← mul_assoc, hweight]
    apply mul_le_mul_of_nonneg_left _ (G.listProb_pos subcritical.le us).le
    exact_mod_cast (show us.length + Term.listDeadLeaves us ≤ (Term.wrapLeaf .s us).leafCount by
      rw [Term.leafCount_wrapLeaf]
      omega)

/-- For every core with `m > 0` leaves, the mean of `m / L`, where `L` is
the leaf count after inserting neutral wrappers, has a positive lower bound
independent of `m`. Each original leaf still accounts for one proposal slot. -/
theorem subcritical_wrapperLeafFraction_lower (subcritical : 4 * G.app * G.leafWeight < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : Term,
      c ≤ ∑' v : Term.ListTuple r.leafCount, G.tupleProb v *
        ((r.leafCount : ℝ) /
          (Term.applyFullRightWrappers r ((Term.fullRightWrappersEquiv r).symm v)).leafCount) := by
  let added (us : List Term) : ℝ := (us.length + Term.listDeadLeaves us : ℕ)
  have added_nonneg (us : List Term) : 0 ≤ added us := Nat.cast_nonneg _
  let mean := ∑' us : List Term, G.listProb us * added us
  have mean_nonneg : 0 ≤ mean :=
    tsum_nonneg fun us => mul_nonneg (G.listProb_pos subcritical.le us).le (added_nonneg us)
  let scale : ℝ := 1 + mean
  have scale_pos : 0 < scale := by dsimp [scale]; linarith
  refine ⟨scale⁻¹, inv_pos.mpr scale_pos, fun r => ?_⟩
  let m : ℝ := r.leafCount
  have m_pos : 0 < m := by
    dsimp only [m]
    exact_mod_cast r.leafCount_pos
  let size (v : Term.ListTuple r.leafCount) : ℝ := 1 + Term.ListTuple.sum added v / m
  have size_pos (v : Term.ListTuple r.leafCount) : 0 < size v := by
    dsimp [size]
    linarith [div_nonneg (listTuple_sum_nonneg added_nonneg v) m_pos.le]
  have leafFraction (v : Term.ListTuple r.leafCount) :
      (r.leafCount : ℝ) /
        (Term.applyFullRightWrappers r ((Term.fullRightWrappersEquiv r).symm v)).leafCount =
      (size v)⁻¹ := by
    rw [Term.leafCount_applyFullRightWrappers, Equiv.apply_symm_apply]
    have sum_added (n : ℕ) (w : Term.ListTuple n) :
        Term.ListTuple.sum added w = Term.ListTuple.sum (fun us => (us.length : ℝ)) w +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) w := by
      induction w with
      | nil => simp
      | cons us rest ih =>
        simp only [Term.ListTuple.sum_cons, ih]
        dsimp [added]
        push_cast
        ring
    rw [show size v = (m + Term.ListTuple.sum added v) / m by
      dsimp [size]; rw [add_div, div_self m_pos.ne']]
    rw [sum_added _ v, ← add_assoc, inv_div]
  simp_rw [leafFraction]
  have probability := G.summable_and_tsum_tupleProb subcritical.le r.leafCount
  have overhead := G.summable_and_tsum_tupleProb_mul_sum subcritical.le added_nonneg
    (G.summable_listProb_mul_addedLeaves subcritical) r.leafCount
  have size_eq (v : Term.ListTuple r.leafCount) :
      G.tupleProb v * size v = G.tupleProb v + (G.tupleProb v * Term.ListTuple.sum added v) / m := by
    dsimp [size]
    rw [mul_add, mul_one, mul_div_assoc]
  have weighted_size : Summable (fun v => G.tupleProb v * size v) :=
    (probability.1.add (overhead.1.div_const m)).congr fun v => (size_eq v).symm
  have mean_size : ∑' v, G.tupleProb v * size v = scale := by
    simp_rw [size_eq]
    rw [probability.1.tsum_add (overhead.1.div_const m), probability.2, tsum_div_const, overhead.2]
    change 1 + m * mean / m = scale
    rw [mul_comm m, mul_div_cancel_right₀ _ m_pos.ne']
  have reciprocal_sum : Summable (fun v => G.tupleProb v * (size v)⁻¹) :=
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (G.tupleProb_pos subcritical.le v).le (inv_nonneg.mpr (size_pos v).le))
      (fun v => mul_le_of_le_one_right (G.tupleProb_pos subcritical.le v).le
        (inv_le_one_of_one_le₀ (by
          dsimp [size]
          linarith [div_nonneg (listTuple_sum_nonneg added_nonneg v) m_pos.le]))) probability.1
  have lower (v : Term.ListTuple r.leafCount) :
      2 / scale - size v / scale ^ 2 ≤ (size v)⁻¹ := by
    field_simp [scale_pos.ne', (size_pos v).ne']
    apply (le_div_iff₀ (size_pos v)).2
    nlinarith [sq_nonneg (size v - scale)]
  have tangent_sum := (probability.1.mul_right (2 / scale)).sub (weighted_size.div_const (scale ^ 2))
  have comparison := tangent_sum.tsum_le_tsum
    (fun v => show G.tupleProb v * (2 / scale) - (G.tupleProb v * size v) / scale ^ 2 ≤
        G.tupleProb v * (size v)⁻¹ by
      simpa only [mul_sub, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (lower v) (G.tupleProb_pos subcritical.le v).le) reciprocal_sum
  rw [Summable.tsum_sub (probability.1.mul_right _) (weighted_size.div_const _),
    tsum_mul_right, tsum_div_const, probability.2, one_mul, mean_size] at comparison
  convert comparison using 1
  field_simp [scale_pos.ne']
  norm_num

private theorem summable_tupleProb_mul_bounded (critical : 4 * G.app * G.leafWeight ≤ 1)
    {m : ℕ} {F : Term.ListTuple m → ℝ} {C : ℝ} (hF : ∀ v, |F v| ≤ C) :
    Summable (fun v : Term.ListTuple m => G.tupleProb v * F v) := by
  refine Summable.of_norm_bounded (g := fun v => G.tupleProb v * C)
    ((G.summable_and_tsum_tupleProb critical m).1.mul_right C) (fun v => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.tupleProb_pos critical v)]
  exact mul_le_mul_of_nonneg_left (hF v) (G.tupleProb_pos critical v).le

private theorem tsum_tupleProb_mul_sum_centered_sq (critical : 4 * G.app * G.leafWeight ≤ 1)
    {g : List Term → ℝ} {N : ℝ} (hN : 0 ≤ N) (hbound : ∀ u, |g u| ≤ N)
    (hmean : ∑' u : List Term, G.listProb u * g u = 0) (m : ℕ) :
    ∑' v : Term.ListTuple m, G.tupleProb v * (Term.ListTuple.sum g v) ^ 2 =
      (m : ℝ) * ∑' u : List Term, G.listProb u * (g u) ^ 2 := by
  have hsum_abs_le (k : ℕ) (v : Term.ListTuple k) : |Term.ListTuple.sum g v| ≤ (k : ℝ) * N := by
    induction v with
    | nil => simp
    | @cons k' x xs ih =>
      rw [Term.ListTuple.sum_cons, Nat.cast_add, Nat.cast_one]
      calc
        |g x + Term.ListTuple.sum g xs| ≤ |g x| + |Term.ListTuple.sum g xs| := abs_add_le _ _
        _ ≤ N + (k' : ℝ) * N := add_le_add (hbound x) ih
        _ = ((k' : ℝ) + 1) * N := by ring
  have hsum_g : Summable (fun u => G.listProb u * g u) :=
    Summable.of_norm_bounded (g := fun u => G.listProb u * N)
      ((G.summable_listProb critical).mul_right N) fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.listProb_pos critical u)]
        exact mul_le_mul_of_nonneg_left (hbound u) (G.listProb_pos critical u).le
  have hsum_g2 : Summable (fun u => G.listProb u * (g u) ^ 2) :=
    Summable.of_norm_bounded (g := fun u => G.listProb u * N ^ 2)
      ((G.summable_listProb critical).mul_right (N ^ 2)) fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.listProb_pos critical u), abs_sq, ← sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hbound u) 2)
          (G.listProb_pos critical u).le
  induction m with
  | zero =>
    have hzero : ∀ v : Term.ListTuple 0, G.tupleProb v * (Term.ListTuple.sum g v) ^ 2 = 0 := fun v => by
      cases v; simp [Term.ListTuple.sum_nil]
    simp [hzero]
  | succ n ih =>
    have hSn : Summable (fun v : Term.ListTuple n => G.tupleProb v * Term.ListTuple.sum g v) :=
      G.summable_tupleProb_mul_bounded critical (hsum_abs_le n)
    have hSn2 : Summable (fun v : Term.ListTuple n => G.tupleProb v * (Term.ListTuple.sum g v) ^ 2) :=
      G.summable_tupleProb_mul_bounded critical (C := ((n : ℝ) * N) ^ 2) fun v => by
        rw [abs_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsum_abs_le n v) 2
    have h1 : Summable (fun p : List Term × Term.ListTuple n =>
        (G.listProb p.1 * (g p.1) ^ 2) * G.tupleProb p.2) :=
      hsum_g2.mul_of_nonneg (G.summable_and_tsum_tupleProb critical n).1
        (fun u => mul_nonneg (G.listProb_pos critical u).le (sq_nonneg _))
        (fun v => (G.tupleProb_pos critical v).le)
    have hprod2 : Summable (fun p : List Term × Term.ListTuple n =>
        (G.listProb p.1 * g p.1) * (G.tupleProb p.2 * Term.ListTuple.sum g p.2)) :=
      Summable.of_norm_bounded
        (g := fun p => (G.listProb p.1 * N) * (G.tupleProb p.2 * ((n : ℝ) * N)))
        (((G.summable_listProb critical).mul_right N).mul_of_nonneg
          ((G.summable_and_tsum_tupleProb critical n).1.mul_right ((n : ℝ) * N))
          (fun u => mul_nonneg (G.listProb_pos critical u).le hN)
          (fun v => mul_nonneg (G.tupleProb_pos critical v).le
            (mul_nonneg (Nat.cast_nonneg _) hN)))
        fun ⟨u, v⟩ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (G.listProb_pos critical u), abs_of_pos (G.tupleProb_pos critical v)]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hbound u) (G.listProb_pos critical u).le)
            (mul_le_mul_of_nonneg_left (hsum_abs_le n v) (G.tupleProb_pos critical v).le)
            (mul_nonneg (G.tupleProb_pos critical v).le (abs_nonneg _))
            (mul_nonneg (G.listProb_pos critical u).le hN)
    have h2 : Summable (fun p : List Term × Term.ListTuple n =>
        2 * ((G.listProb p.1 * g p.1) * (G.tupleProb p.2 * Term.ListTuple.sum g p.2))) :=
      hprod2.mul_left 2
    have h3 : Summable (fun p : List Term × Term.ListTuple n =>
        G.listProb p.1 * (G.tupleProb p.2 * (Term.ListTuple.sum g p.2) ^ 2)) :=
      (G.summable_listProb critical).mul_of_nonneg hSn2
        (fun u => (G.listProb_pos critical u).le)
        (fun v => mul_nonneg (G.tupleProb_pos critical v).le (sq_nonneg _))
    rw [← (listTupleConsEquiv n).symm.tsum_eq]
    have heq : (fun p : List Term × Term.ListTuple n =>
        G.tupleProb ((listTupleConsEquiv n).symm p) *
          (Term.ListTuple.sum g ((listTupleConsEquiv n).symm p)) ^ 2) =
      fun p => ((G.listProb p.1 * (g p.1) ^ 2) * G.tupleProb p.2 +
        2 * ((G.listProb p.1 * g p.1) * (G.tupleProb p.2 * Term.ListTuple.sum g p.2))) +
        G.listProb p.1 * (G.tupleProb p.2 * (Term.ListTuple.sum g p.2) ^ 2) := by
      ext ⟨u, v⟩
      simp only [listTupleConsEquiv, Equiv.coe_fn_symm_mk, tupleProb, Term.ListTuple.prod_cons,
        Term.ListTuple.sum_cons]
      ring
    rw [heq, (h1.add h2).tsum_add h3, h1.tsum_add h2]
    have ht1 : ∑' p : List Term × Term.ListTuple n, (G.listProb p.1 * (g p.1) ^ 2) * G.tupleProb p.2 =
        (∑' u, G.listProb u * (g u) ^ 2) * (∑' v : Term.ListTuple n, G.tupleProb v) :=
      prod_tsum_mul (f := fun u => G.listProb u * (g u) ^ 2) (g := G.tupleProb)
        (G.summable_and_tsum_tupleProb critical n).1 h1
    have ht2 : ∑' p : List Term × Term.ListTuple n,
        2 * ((G.listProb p.1 * g p.1) * (G.tupleProb p.2 * Term.ListTuple.sum g p.2)) = 0 := by
      rw [tsum_mul_left,
        prod_tsum_mul (f := fun u => G.listProb u * g u)
          (g := fun v => G.tupleProb v * Term.ListTuple.sum g v) hSn hprod2,
        hmean, zero_mul, mul_zero]
    have ht3 : ∑' p : List Term × Term.ListTuple n,
        G.listProb p.1 * (G.tupleProb p.2 * (Term.ListTuple.sum g p.2) ^ 2) =
        (∑' u, G.listProb u) * (∑' v : Term.ListTuple n, G.tupleProb v * (Term.ListTuple.sum g v) ^ 2) :=
      prod_tsum_mul (f := G.listProb)
        (g := fun v => G.tupleProb v * (Term.ListTuple.sum g v) ^ 2) hSn2 h3
    rw [ht1, ht2, ht3, (G.summable_and_tsum_tupleProb critical n).2, G.tsum_listProb critical, ih,
      Nat.cast_add, Nat.cast_one]
    ring

/-- At criticality `4 * G.app * G.leafWeight = 1`, the truncated dead-leaf mean
`∑' us, G.listProb us * min (listDeadLeaves us) N` can be made arbitrarily large. -/
private theorem exists_truncated_deadLeaves_mean_ge (critical : 4 * G.app * G.leafWeight = 1)
    (B : ℝ) :
    ∃ N : ℝ, 0 < N ∧ B ≤ ∑' us : List Term, G.listProb us * min (Term.listDeadLeaves us : ℝ) N := by
  have hcoeff_pos : 0 < (1 - G.delta) * G.app ^ 2 * G.k :=
    mul_pos (mul_pos (G.one_sub_delta_pos critical.le) (sq_pos_of_pos G.app_pos)) G.k_pos
  have hnot : ¬ Summable G.weightedLeaves := G.weightedLeaves_not_summable_at_critical critical
  have hnot_bdd : ¬ ∃ C : ℝ, ∀ s : Finset Term, ∑ u ∈ s, G.weightedLeaves u ≤ C := by
    intro ⟨C, hC⟩
    exact hnot (summable_of_sum_le (fun u => by unfold weightedLeaves; positivity [G.weight_pos u]) hC)
  push Not at hnot_bdd
  obtain ⟨S, hS⟩ := hnot_bdd (max 1 (B / ((1 - G.delta) * G.app ^ 2 * G.k)))
  let N : ℝ := max 1 ((S.sup Term.leafCount : ℕ) : ℝ)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨N, hN_pos, ?_⟩
  have hsum_trunc : Summable (fun us : List Term => G.listProb us * min (Term.listDeadLeaves us : ℝ) N) :=
    Summable.of_nonneg_of_le
      (fun us => mul_nonneg (G.listProb_pos critical.le us).le (le_min (Nat.cast_nonneg _) hN_pos.le))
      (fun us => mul_le_mul_of_nonneg_left (min_le_right _ _) (G.listProb_pos critical.le us).le)
      ((G.summable_listProb critical.le).mul_right N)
  let emb : Term ↪ List Term := ⟨fun u => [u], fun _ _ h => List.cons.inj h |>.1⟩
  have hfin : ∑ us ∈ S.map emb, G.listProb us * min (Term.listDeadLeaves us : ℝ) N ≤
      ∑' us : List Term, G.listProb us * min (Term.listDeadLeaves us : ℝ) N :=
    hsum_trunc.sum_le_tsum (S.map emb) fun us _ =>
      mul_nonneg (G.listProb_pos critical.le us).le (le_min (Nat.cast_nonneg _) hN_pos.le)
  have hmap_eq : ∑ us ∈ S.map emb, G.listProb us * min (Term.listDeadLeaves us : ℝ) N =
      ((1 - G.delta) * G.app ^ 2 * G.k) * ∑ u ∈ S, G.weightedLeaves u := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hleN : (u.leafCount : ℝ) ≤ N :=
      (by exact_mod_cast Finset.le_sup (f := Term.leafCount) hu : (u.leafCount : ℝ) ≤
        ((S.sup Term.leafCount : ℕ) : ℝ)).trans (le_max_right _ _)
    have hdead : (Term.listDeadLeaves [u] : ℝ) = (u.leafCount : ℝ) := by
      simp [Term.listDeadLeaves]
    change G.listProb [u] * min (Term.listDeadLeaves [u] : ℝ) N = _
    rw [hdead, min_eq_left hleN]
    unfold listProb weightedLeaves Term.leafCount
    simp only [listWeight, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  have hB_le : B ≤ ((1 - G.delta) * G.app ^ 2 * G.k) * ∑ u ∈ S, G.weightedLeaves u := by
    have h1 : B / ((1 - G.delta) * G.app ^ 2 * G.k) ≤ ∑ u ∈ S, G.weightedLeaves u :=
      (le_max_right _ _).trans hS.le
    calc
      B = ((1 - G.delta) * G.app ^ 2 * G.k) * (B / ((1 - G.delta) * G.app ^ 2 * G.k)) :=
        (mul_div_cancel₀ B hcoeff_pos.ne').symm
      _ ≤ ((1 - G.delta) * G.app ^ 2 * G.k) * ∑ u ∈ S, G.weightedLeaves u :=
        mul_le_mul_of_nonneg_left h1 hcoeff_pos.le
  exact hB_le.trans (hmap_eq ▸ hfin)

/-- Core Chebyshev bound on `Term.ListTuple m` at criticality: for any `B > 0`
with truncated dead-leaf mean `≥ B` at cutoff `N > 0`, the expected ratio
`(m + ∑ |U_i|) / (m + ∑ |U_i| + ∑ D_i)` is at most `4 * N^2 / (B^2 * m) + 6 / B`. -/
private theorem tuple_ratio_expectation_le (critical : 4 * G.app * G.leafWeight ≤ 1)
    {B N : ℝ} (hB : 0 < B) (hN : 0 < N)
    (hmean_ge : B ≤ ∑' us : List Term, G.listProb us * min (Term.listDeadLeaves us : ℝ) N)
    {m : ℕ} (hm : 0 < m) :
    ∑' v : Term.ListTuple m, G.tupleProb v *
      (((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
        ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v)) ≤
      4 * N ^ 2 / (B ^ 2 * (m : ℝ)) + 6 / B := by
  let f (us : List Term) : ℝ := min (Term.listDeadLeaves us : ℝ) N
  have hf_nn (us : List Term) : 0 ≤ f us := le_min (Nat.cast_nonneg _) hN.le
  have hf_le (us : List Term) : f us ≤ N := min_le_right _ _
  have hf_le_dead (us : List Term) : f us ≤ (Term.listDeadLeaves us : ℝ) := min_le_left _ _
  let μ : ℝ := ∑' us : List Term, G.listProb us * f us
  have hB_le_μ : B ≤ μ := hmean_ge
  have hμ_le_N : μ ≤ N := by
    have hsum_f : Summable (fun us => G.listProb us * f us) :=
      Summable.of_nonneg_of_le (fun us => mul_nonneg (G.listProb_pos critical us).le (hf_nn us))
        (fun us => mul_le_mul_of_nonneg_left (hf_le us) (G.listProb_pos critical us).le)
        ((G.summable_listProb critical).mul_right N)
    calc
      μ ≤ ∑' us, G.listProb us * N :=
        hsum_f.tsum_le_tsum (fun us => mul_le_mul_of_nonneg_left (hf_le us)
          (G.listProb_pos critical us).le) ((G.summable_listProb critical).mul_right N)
      _ = N := by rw [tsum_mul_right, G.tsum_listProb critical, one_mul]
  let g (us : List Term) : ℝ := f us - μ
  have hg_bound (us : List Term) : |g us| ≤ N := by
    rw [abs_le]
    constructor <;> linarith [hf_nn us, hf_le us, hB_le_μ, hμ_le_N]
  have hg_mean : ∑' us : List Term, G.listProb us * g us = 0 := by
    have hsum_f : Summable (fun us => G.listProb us * f us) :=
      Summable.of_nonneg_of_le (fun us => mul_nonneg (G.listProb_pos critical us).le (hf_nn us))
        (fun us => mul_le_mul_of_nonneg_left (hf_le us) (G.listProb_pos critical us).le)
        ((G.summable_listProb critical).mul_right N)
    have heq : (fun us => G.listProb us * g us) = fun us => G.listProb us * f us - G.listProb us * μ := by
      ext us; unfold g; ring
    rw [heq, hsum_f.tsum_sub ((G.summable_listProb critical).mul_right μ), tsum_mul_right,
      G.tsum_listProb critical, one_mul, sub_self]
  have hlen_nn : ∀ v : Term.ListTuple m, 0 ≤ Term.ListTuple.sum (fun us => (us.length : ℝ)) v :=
    fun v => listTuple_sum_nonneg (fun _ => Nat.cast_nonneg _) v
  have hdead_nn : ∀ v : Term.ListTuple m,
      0 ≤ Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v :=
    fun v => listTuple_sum_nonneg (fun _ => Nat.cast_nonneg _) v
  have hsum_f_le_dead : ∀ v : Term.ListTuple m,
      Term.ListTuple.sum f v ≤ Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v :=
    fun v => listTuple_sum_le_sum hf_le_dead v
  have hsum_g_eq : ∀ v : Term.ListTuple m,
      Term.ListTuple.sum g v = Term.ListTuple.sum f v - (m : ℝ) * μ :=
    fun v => listTuple_sum_sub_const f μ v
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbm_pos : 0 < (B / 2) * (m : ℝ) := by positivity
  -- Pointwise upper bound on the ratio:
  have hpt (v : Term.ListTuple m) :
      ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
        ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v) ≤
      (Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2 +
        (2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) := by
    have hnum_pos : 0 < (m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v := by
      linarith [hlen_nn v]
    have hden_ge : (m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v ≤
        (m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v := by
      linarith [hdead_nn v]
    by_cases hlt : Term.ListTuple.sum f v < (B / 2) * (m : ℝ)
    · have h1 : ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
          ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
            Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v) ≤ 1 :=
        (div_le_one (hnum_pos.trans_le hden_ge)).mpr hden_ge
      have hdiff : (B / 2) * (m : ℝ) ≤ -Term.ListTuple.sum g v := by
        rw [hsum_g_eq v]
        nlinarith [hB_le_μ, hm_pos]
      have hsq : ((B / 2) * (m : ℝ)) ^ 2 ≤ (Term.ListTuple.sum g v) ^ 2 := by
        have := pow_le_pow_left₀ hbm_pos.le hdiff 2
        simpa [neg_sq] using this
      have h2 : 1 ≤ (Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2 :=
        (one_le_div (sq_pos_of_pos hbm_pos)).mpr hsq
      have h3 : 0 ≤ (2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) :=
        mul_nonneg (by positivity) hnum_pos.le
      linarith
    · push Not at hlt
      have hden_ge_bm : (B / 2) * (m : ℝ) ≤
          (m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
            Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v := by
        linarith [hsum_f_le_dead v]
      have h1 : ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
          ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
            Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v) ≤
          ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) / ((B / 2) * (m : ℝ)) :=
        div_le_div_of_nonneg_left hnum_pos.le hbm_pos hden_ge_bm
      have heq_r : ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) / ((B / 2) * (m : ℝ)) =
          (2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) := by
        field_simp [hB.ne', hm_pos.ne']
      have hsq_nn : 0 ≤ (Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2 := by positivity
      linarith
  have hsum_lhs : Summable (fun v : Term.ListTuple m => G.tupleProb v *
      (((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
        ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v))) := by
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
      (G.summable_and_tsum_tupleProb critical m).1
    · exact mul_nonneg (G.tupleProb_pos critical v).le
        (div_nonneg (by linarith [hlen_nn v]) (by linarith [hlen_nn v, hdead_nn v]))
    · apply mul_le_of_le_one_right (G.tupleProb_pos critical v).le
      exact (div_le_one (by linarith [hlen_nn v, hdead_nn v])).mpr (by linarith [hdead_nn v])
  have hsum_g_abs (v : Term.ListTuple m) : |Term.ListTuple.sum g v| ≤ (m : ℝ) * N :=
    listTuple_sum_abs_le hg_bound v
  have hsum_sq : Summable (fun v : Term.ListTuple m =>
      G.tupleProb v * ((Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2)) := by
    have h := G.summable_tupleProb_mul_bounded critical (m := m) (C := ((m : ℝ) * N) ^ 2)
      (F := fun v => (Term.ListTuple.sum g v) ^ 2) fun v => by
        rw [abs_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsum_g_abs v) 2
    exact (h.div_const (((B / 2) * (m : ℝ)) ^ 2)).congr fun v => by ring
  have hsum_len := G.summable_and_tsum_tupleProb_mul_sum critical (fun us => Nat.cast_nonneg _)
    (G.summable_listProb_mul_length critical).1 m
  have hsum_lin : Summable (fun v : Term.ListTuple m =>
      G.tupleProb v * ((2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v))) := by
    have h1 := ((G.summable_and_tsum_tupleProb critical m).1.mul_right (m : ℝ)).add hsum_len.1
    exact (h1.mul_left (2 / (B * (m : ℝ)))).congr fun v => by ring
  have hmain := hsum_lhs.tsum_le_tsum
    (fun v => by
      have := mul_le_mul_of_nonneg_left (hpt v) (G.tupleProb_pos critical v).le
      linarith)
    (hsum_sq.add hsum_lin)
  rw [hsum_sq.tsum_add hsum_lin] at hmain
  have hpart1 : ∑' v : Term.ListTuple m,
      G.tupleProb v * ((Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2) ≤
      4 * N ^ 2 / (B ^ 2 * (m : ℝ)) := by
    have hdiv : (∑' v : Term.ListTuple m,
        G.tupleProb v * ((Term.ListTuple.sum g v) ^ 2 / ((B / 2) * (m : ℝ)) ^ 2)) =
      (∑' v : Term.ListTuple m, G.tupleProb v * (Term.ListTuple.sum g v) ^ 2) /
        ((B / 2) * (m : ℝ)) ^ 2 := by
      rw [← tsum_div_const]
      apply tsum_congr; intro v; ring
    rw [hdiv, G.tsum_tupleProb_mul_sum_centered_sq critical hN.le hg_bound hg_mean m]
    have hvar_le : ∑' u : List Term, G.listProb u * (g u) ^ 2 ≤ N ^ 2 := by
      have hsg2 : Summable (fun u => G.listProb u * (g u) ^ 2) :=
        Summable.of_nonneg_of_le
          (fun u => mul_nonneg (G.listProb_pos critical u).le (sq_nonneg _))
          (fun u => mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound u) 2)
            (G.listProb_pos critical u).le)
          ((G.summable_listProb critical).mul_right (N ^ 2))
      calc
        ∑' u, G.listProb u * (g u) ^ 2 ≤ ∑' u, G.listProb u * N ^ 2 :=
          hsg2.tsum_le_tsum (fun u => mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound u) 2)
            (G.listProb_pos critical u).le) ((G.summable_listProb critical).mul_right (N ^ 2))
        _ = N ^ 2 := by rw [tsum_mul_right, G.tsum_listProb critical, one_mul]
    calc
      (m : ℝ) * (∑' u, G.listProb u * (g u) ^ 2) / ((B / 2) * (m : ℝ)) ^ 2
          ≤ (m : ℝ) * N ^ 2 / ((B / 2) * (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le hm_pos.le) (sq_nonneg _)
      _ = 4 * N ^ 2 / (B ^ 2 * (m : ℝ)) := by field_simp [hB.ne', hm_pos.ne']; ring
  have hpart2 : ∑' v : Term.ListTuple m,
      G.tupleProb v * ((2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v)) ≤
      6 / B := by
    have heq2 : (∑' v : Term.ListTuple m,
        G.tupleProb v * ((2 / (B * (m : ℝ))) * ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v))) =
      (2 / (B * (m : ℝ))) *
        ((∑' v : Term.ListTuple m, G.tupleProb v * (m : ℝ)) +
          ∑' v : Term.ListTuple m, G.tupleProb v * Term.ListTuple.sum (fun us => (us.length : ℝ)) v) := by
      rw [← ((G.summable_and_tsum_tupleProb critical m).1.mul_right (m : ℝ)).tsum_add hsum_len.1,
        ← tsum_mul_left]
      apply tsum_congr; intro v; ring
    rw [heq2, tsum_mul_right, (G.summable_and_tsum_tupleProb critical m).2, one_mul, hsum_len.2]
    have hlen_le : ∑' u : List Term, G.listProb u * (u.length : ℝ) ≤ 2 :=
      (G.summable_listProb_mul_length critical).2
    calc
      (2 / (B * (m : ℝ))) * ((m : ℝ) + (m : ℝ) * ∑' u, G.listProb u * (u.length : ℝ))
          ≤ (2 / (B * (m : ℝ))) * ((m : ℝ) + (m : ℝ) * 2) :=
            mul_le_mul_of_nonneg_left
              (by linarith [mul_le_mul_of_nonneg_left hlen_le hm_pos.le]) (by positivity)
      _ = 6 / B := by field_simp [hB.ne', hm_pos.ne']; ring
  linarith

/-- Per-core bound: on the sub-fiber `applyFullRightWrappers r` of any right-core `r`,
the weighted sum of `aliveLeafCount / leafCount` is at most `(4*N^2/(B^2*L(r)) + 6/B)`
times the total weight of that sub-fiber. -/
private theorem rightCore_subfiber_bound (critical : 4 * G.app * G.leafWeight ≤ 1)
    {B N : ℝ} (hB : 0 < B) (hN : 0 < N)
    (hmean_ge : B ≤ ∑' us : List Term, G.listProb us * min (Term.listDeadLeaves us : ℝ) N)
    (r : Term) :
    ∑' w : Term.FullRightWrappers r,
      ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r w) *
        (((Term.applyFullRightWrappers r w).aliveLeafCount : ℝ) /
          ((Term.applyFullRightWrappers r w).leafCount : ℝ))) ≤
    ENNReal.ofReal (4 * N ^ 2 / (B ^ 2 * (r.leafCount : ℝ)) + 6 / B) *
      ∑' w : Term.FullRightWrappers r,
        ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r w)) := by
  let m := r.leafCount
  have hm_pos : 0 < m := r.leafCount_pos
  have h1md_pos : 0 < 1 - G.delta := G.one_sub_delta_pos critical
  let scale : ℝ := G.weight r / (1 - G.delta) ^ m
  have hscale_pos : 0 < scale := div_pos (G.weight_pos r) (pow_pos h1md_pos m)
  have hwt_prob (w : Term.FullRightWrappers r) :
      G.weight (Term.applyFullRightWrappers r w) =
        scale * G.tupleProb (Term.fullRightWrappersEquiv r w) := by
    rw [G.weight_applyFullRightWrappers r w]
    have hprod_prob : ∀ {k : ℕ} (v : Term.ListTuple k),
        G.tupleProb v = (1 - G.delta) ^ k * Term.ListTuple.prod G.listWeight v := by
      intro k v
      induction v with
      | nil => simp [tupleProb]
      | @cons k' x xs ih =>
        simp only [tupleProb, Term.ListTuple.prod_cons, listProb, pow_succ] at ih ⊢
        rw [ih]; ring
    rw [hprod_prob]
    unfold scale
    field_simp [(pow_pos h1md_pos m).ne']
    rfl
  have htotal_w : ∑' w : Term.FullRightWrappers r,
      ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r w)) = ENNReal.ofReal scale := by
    simp_rw [hwt_prob, ENNReal.ofReal_mul hscale_pos.le, ENNReal.tsum_mul_left]
    rw [(Term.fullRightWrappersEquiv r).tsum_eq (fun v => ENNReal.ofReal (G.tupleProb v)),
      ← ENNReal.ofReal_tsum_of_nonneg (fun v => (G.tupleProb_pos critical v).le)
        (G.summable_and_tsum_tupleProb critical m).1,
      (G.summable_and_tsum_tupleProb critical m).2, ENNReal.ofReal_one, mul_one]
  rw [htotal_w]
  have hratio_le (w : Term.FullRightWrappers r) :
      ((Term.applyFullRightWrappers r w).aliveLeafCount : ℝ) /
        ((Term.applyFullRightWrappers r w).leafCount : ℝ) ≤
      ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) (Term.fullRightWrappersEquiv r w)) /
        ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) (Term.fullRightWrappersEquiv r w) +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) (Term.fullRightWrappersEquiv r w)) := by
    rw [Term.leafCount_applyFullRightWrappers r w]
    exact div_le_div_of_nonneg_right (Term.aliveLeafCount_applyFullRightWrappers_le r w)
      (by rw [← Term.leafCount_applyFullRightWrappers r w]; positivity)
  have hstep1 : ∑' w : Term.FullRightWrappers r,
      ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r w) *
        (((Term.applyFullRightWrappers r w).aliveLeafCount : ℝ) /
          ((Term.applyFullRightWrappers r w).leafCount : ℝ))) ≤
      ENNReal.ofReal scale *
        ∑' v : Term.ListTuple m, ENNReal.ofReal (G.tupleProb v *
          (((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
            ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
              Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v))) := by
    rw [← ENNReal.tsum_mul_left, ← (Term.fullRightWrappersEquiv r).tsum_eq]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [hwt_prob w, ← ENNReal.ofReal_mul hscale_pos.le, mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hratio_le w)
        (G.tupleProb_pos critical _).le) hscale_pos.le)
  refine hstep1.trans ?_
  rw [mul_comm (ENNReal.ofReal scale)]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have hlen_nn : ∀ v : Term.ListTuple m, 0 ≤ Term.ListTuple.sum (fun us => (us.length : ℝ)) v :=
    fun v => listTuple_sum_nonneg (fun _ => Nat.cast_nonneg _) v
  have hdead_nn : ∀ v : Term.ListTuple m,
      0 ≤ Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v :=
    fun v => listTuple_sum_nonneg (fun _ => Nat.cast_nonneg _) v
  have hsum_v : Summable (fun v : Term.ListTuple m => G.tupleProb v *
      (((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v) /
        ((m : ℝ) + Term.ListTuple.sum (fun us => (us.length : ℝ)) v +
          Term.ListTuple.sum (fun us => (Term.listDeadLeaves us : ℝ)) v))) := by
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
      (G.summable_and_tsum_tupleProb critical m).1
    · exact mul_nonneg (G.tupleProb_pos critical v).le
        (div_nonneg (by positivity [hlen_nn v]) (by positivity [hlen_nn v, hdead_nn v]))
    · apply mul_le_of_le_one_right (G.tupleProb_pos critical v).le
      exact (div_le_one (by positivity [hlen_nn v, hdead_nn v, hm_pos])).mpr
        (by linarith [hdead_nn v])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v =>
    mul_nonneg (G.tupleProb_pos critical v).le
      (div_nonneg (by positivity [hlen_nn v]) (by positivity [hlen_nn v, hdead_nn v]))) hsum_v]
  exact ENNReal.ofReal_le_ofReal (G.tuple_ratio_expectation_le critical hB hN hmean_ge hm_pos)

/-- **Uniform high-complexity collapse at criticality (`4 * G.app * G.leafWeight = 1`):**
For every `ε > 0`, there exists a complexity threshold `M : ℕ` such that EVERY
represented `H*`-class `c` whose representatives all have at least `M` leaves
satisfies `G.singletonExitConductance c < ε`. -/
theorem critical_singletonExitConductance_collapse (critical : 4 * G.app * G.leafWeight = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ c : Observation.Behavior,
      (∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) →
      (∀ t : Term, (Algebra.denote t : Observation.Behavior) = c → M ≤ t.leafCount) →
      G.singletonExitConductance c < ε := by
  let B : ℝ := 12 / ε
  have hB : 0 < B := by positivity
  obtain ⟨N, hN, hmean_ge⟩ := G.exists_truncated_deadLeaves_mean_ge critical B
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * N ^ 2 / (B ^ 2 * ε))
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast this
  refine ⟨M, hM_pos, fun c hc hmin => ?_⟩
  have hbound_lt : 4 * N ^ 2 / (B ^ 2 * (M : ℝ)) + 6 / B < ε := by
    have h1 : 6 / B = ε / 2 := by unfold B; field_simp [hε.ne']; ring
    have hM_pos' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h2 : 4 * N ^ 2 / (B ^ 2 * (M : ℝ)) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 : 8 * N ^ 2 < (M : ℝ) * (B ^ 2 * ε) := (div_lt_iff₀ (by positivity)).mp hM
      linarith
    linarith
  have hfib_pos : 0 < G.fiberWeight c := G.fiberWeight_pos critical.le hc
  let coeff : ℝ := 4 * N ^ 2 / (B ^ 2 * (M : ℝ)) + 6 / B
  have hcoeff_nn : 0 ≤ coeff := by positivity
  have hmain_enn :
      ∑' t : Term, ENNReal.ofReal (G.fiberTermWeight c t * ((t.sensitiveLeafCount : ℝ) / (t.leafCount : ℝ))) ≤
      ENNReal.ofReal coeff * ENNReal.ofReal (G.fiberWeight c) := by
    have hfib_enn : ENNReal.ofReal (G.fiberWeight c) =
        ∑' t : Term, ENNReal.ofReal (G.fiberTermWeight c t) := by
      rw [fiberWeight, ENNReal.ofReal_tsum_of_nonneg (G.fiberTermWeight_nonneg c)
        (G.summable_fiberTermWeight critical.le c)]
    rw [hfib_enn]
    -- Reindex both sides by `Term.rightCoreEquiv`:
    rw [← Term.rightCoreEquiv.symm.tsum_eq, ← Term.rightCoreEquiv.symm.tsum_eq,
      ENNReal.tsum_sigma', ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    by_cases hr : (Algebra.denote r.1 : Observation.Behavior) = c
    · have hM_le_r : (M : ℝ) ≤ (r.1.leafCount : ℝ) := by exact_mod_cast hmin r.1 hr
      have hcoeff_r : 4 * N ^ 2 / (B ^ 2 * (r.1.leafCount : ℝ)) + 6 / B ≤ coeff := by
        unfold coeff
        have h1 : 4 * N ^ 2 / (B ^ 2 * (r.1.leafCount : ℝ)) ≤ 4 * N ^ 2 / (B ^ 2 * (M : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hM_le_r (sq_nonneg B))
        linarith
      have hterm_le (w : Term.FullRightWrappers r.1) :
          ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w) *
            (((Term.applyFullRightWrappers r.1 w).sensitiveLeafCount : ℝ) /
              ((Term.applyFullRightWrappers r.1 w).leafCount : ℝ))) ≤
          ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r.1 w) *
            (((Term.applyFullRightWrappers r.1 w).aliveLeafCount : ℝ) /
              ((Term.applyFullRightWrappers r.1 w).leafCount : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hden : (Algebra.denote (Term.applyFullRightWrappers r.1 w) : Observation.Behavior) = c :=
          (Term.applyFullRightWrappers_denote r.1 w).trans hr
        rw [fiberTermWeight, ite_eq_left hden]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast Term.sensitiveLeafCount_le_aliveLeafCount _)
            (Nat.cast_nonneg _)) (G.weight_pos _).le
      have hrhs_eq (w : Term.FullRightWrappers r.1) :
          ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w)) =
            ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r.1 w)) := by
        have hden : (Algebra.denote (Term.applyFullRightWrappers r.1 w) : Observation.Behavior) = c :=
          (Term.applyFullRightWrappers_denote r.1 w).trans hr
        rw [fiberTermWeight, ite_eq_left hden]
      change ∑' w : Term.FullRightWrappers r.1,
        ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w) *
          (((Term.applyFullRightWrappers r.1 w).sensitiveLeafCount : ℝ) /
            ((Term.applyFullRightWrappers r.1 w).leafCount : ℝ))) ≤
        ENNReal.ofReal coeff * ∑' w : Term.FullRightWrappers r.1,
          ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w))
      simp_rw [hrhs_eq]
      exact (ENNReal.tsum_le_tsum hterm_le).trans
        ((G.rightCore_subfiber_bound critical.le hB hN hmean_ge r.1).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoeff_r) zero_le))
    · have hzero (w : Term.FullRightWrappers r.1) :
          G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w) = 0 := by
        have hne : (Algebra.denote (Term.applyFullRightWrappers r.1 w) : Observation.Behavior) ≠ c := by
          rw [Term.applyFullRightWrappers_denote]; exact hr
        rw [fiberTermWeight, ite_eq_right hne]
      change ∑' w : Term.FullRightWrappers r.1,
        ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w) * _) ≤ _
      simp [hzero]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun t => mul_nonneg (G.fiberTermWeight_nonneg c t) (by positivity))
      (G.summable_fiberTermWeight_mul_sensitiveFraction critical.le c),
    ← ENNReal.ofReal_mul hcoeff_nn] at hmain_enn
  have hmain_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoeff_nn hfib_pos.le)).mp hmain_enn
  have hsens_le : G.fiberExpectedSensitiveFraction c ≤ coeff :=
    (div_le_iff₀ hfib_pos).mpr hmain_real
  exact ((G.singletonExitConductance_sensitiveLeaf_sandwich critical.le c).2.trans hsens_le).trans_lt hbound_lt

/-- Explicit SKJ term representing `Observation.Behavior.nestedPair n`. -/
private def nestedPairTerm : ℕ → Term
  | 0 => .bottom
  | n + 1 => .app (.app .pair .top) (nestedPairTerm n)

private theorem denote_nestedPairTerm (n : ℕ) :
    (Algebra.denote (nestedPairTerm n) : Observation.Behavior) =
      Observation.Behavior.nestedPair n := by
  induction n with
  | zero =>
    rw [nestedPairTerm, Observation.Behavior.nestedPair_zero]
    exact Observation.Behavior.denote_bottom
  | succ n ih =>
    rw [nestedPairTerm, Observation.Behavior.nestedPair_succ]
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .pair) (Algebra.denote .top))
      (Algebra.denote (nestedPairTerm n)) = _
    rw [Observation.Behavior.denote_top, ih]
    rfl

/-- For every complexity bound `M : ℕ`, there exists a represented behavior `c` whose
representatives all have at least `M` leaves and whose fiber weight is at most half of
`G.totalWeight`. -/
theorem exists_highComplexity_represented (critical : 4 * G.app * G.leafWeight ≤ 1) (M : ℕ) :
    ∃ c : RepresentedBehavior,
      (∀ t : Term, (Algebra.denote t : Observation.Behavior) = c.1 → M ≤ t.leafCount) ∧
      G.fiberWeight c.1 ≤ G.totalWeight / 2 := by
  classical
  let small : Finset Observation.Behavior :=
    (Term.depthTerms M).image (Algebra.denote : Term → Observation.Behavior)
  have hcard_lt : ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧
      Observation.Behavior.nestedPair n₁ ∉ small ∧
      Observation.Behavior.nestedPair n₂ ∉ small := by
    let S := Finset.range (small.card + 2)
    have hnot : ¬ ∀ n ∈ S, Observation.Behavior.nestedPair n ∈ small := by
      intro hall
      have hle := Finset.card_le_card_of_injOn Observation.Behavior.nestedPair
        (fun n hn => hall n hn)
        (fun a _ b _ h => Observation.Behavior.nestedPair_strictMono.injective h)
      simp [S] at hle
    push Not at hnot
    obtain ⟨n₁, hn₁, hnotin₁⟩ := hnot
    have hnot2 : ¬ ∀ n ∈ Finset.range (small.card + 2),
        Observation.Behavior.nestedPair n ∈ insert (Observation.Behavior.nestedPair n₁) small := by
      intro hall
      have hle := Finset.card_le_card_of_injOn Observation.Behavior.nestedPair
        (fun n hn => hall n hn)
        (fun a _ b _ h => Observation.Behavior.nestedPair_strictMono.injective h)
      have hcard_ins : (insert (Observation.Behavior.nestedPair n₁) small).card ≤ small.card + 1 :=
        Finset.card_insert_le _ _
      simp only [Finset.card_range] at hle
      omega
    push Not at hnot2
    obtain ⟨n₂, _, hnotin₂⟩ := hnot2
    refine ⟨n₁, n₂, ?_, hnotin₁, fun h => hnotin₂ (Finset.mem_insert_of_mem h)⟩
    intro heq
    subst heq
    exact hnotin₂ (Finset.mem_insert_self _ _)
  obtain ⟨n₁, n₂, hne, hnot₁, hnot₂⟩ := hcard_lt
  let c₁ : RepresentedBehavior := ⟨Observation.Behavior.nestedPair n₁, ⟨nestedPairTerm n₁, denote_nestedPairTerm n₁⟩⟩
  let c₂ : RepresentedBehavior := ⟨Observation.Behavior.nestedPair n₂, ⟨nestedPairTerm n₂, denote_nestedPairTerm n₂⟩⟩
  have hcne : c₁ ≠ c₂ := fun h => hne (Observation.Behavior.nestedPair_strictMono.injective (congrArg Subtype.val h))
  have hsum_pair : G.fiberWeight c₁.1 + G.fiberWeight c₂.1 ≤ G.totalWeight := by
    have h2 : ∑ c ∈ ({c₁, c₂} : Finset RepresentedBehavior), G.fiberWeight c.1 ≤
        ∑' c : RepresentedBehavior, G.fiberWeight c.1 :=
      (G.summable_fiberWeight_represented critical).sum_le_tsum {c₁, c₂}
        (fun c _ => G.fiberWeight_nonneg c.1)
    rw [Finset.sum_pair hcne, G.tsum_fiberWeight_represented critical] at h2
    exact h2
  have hmin_of_not_small : ∀ {c : Observation.Behavior}, c ∉ small →
      ∀ t : Term, (Algebra.denote t : Observation.Behavior) = c → M ≤ t.leafCount := by
    intro c hnot t ht
    by_contra! hlt
    have hdepth : t.depth ≤ M := t.depth_le_appCount.trans (by unfold Term.leafCount at hlt; omega)
    exact hnot (Finset.mem_image.mpr ⟨t, Term.mem_depthTerms.mpr hdepth, ht⟩)
  by_cases hle₁ : G.fiberWeight c₁.1 ≤ G.totalWeight / 2
  · exact ⟨c₁, hmin_of_not_small hnot₁, hle₁⟩
  · exact ⟨c₂, hmin_of_not_small hnot₂, by linarith⟩

/-- **Conjecture C2 (Part 1, singleton conductance collapse):**
At criticality `4 * G.app * G.leafWeight = 1`, the infimum of singleton normalized
term-clock exit conductances over all represented `H*`-classes is zero. -/
theorem critical_iInf_singletonExitConductance_eq_zero (critical : 4 * G.app * G.leafWeight = 1) :
    (⨅ c : RepresentedBehavior, ENNReal.ofReal (G.singletonExitConductance c.1)) = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨r, _, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr_pos' : 0 < r := ENNReal.ofReal_pos.mp (by simpa using hr_pos)
  obtain ⟨M, _, hcoll⟩ := G.critical_singletonExitConductance_collapse critical hr_pos'
  obtain ⟨c, hmin, _⟩ := G.exists_highComplexity_represented critical.le M
  exact (iInf_le _ c).trans ((ENNReal.ofReal_le_ofReal (hcoll c.1 c.2 hmin).le).trans hr_lt.le)

/-- **Conjecture C2 (Part 1, term-clock spectral gap collapse):**
At criticality `4 * G.app * G.leafWeight = 1`, the global term-clock variational gap
`G.contextualGap .perTerm` collapses to `0` — in sharp contrast to the uniformly
positive per-leaf-clock gap `0 < ENNReal.ofReal (G.redrawFactor / 2) ≤ G.contextualGap .perLeaf`
(`GrammarWeights.perLeaf_gap_lower`). -/
theorem critical_perTerm_contextualGap_eq_zero (critical : 4 * G.app * G.leafWeight = 1) :
    G.contextualGap .perTerm = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨r, _, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr_pos' : 0 < r := ENNReal.ofReal_pos.mp (by simpa using hr_pos)
  obtain ⟨M, _, hcoll⟩ := G.critical_singletonExitConductance_collapse critical (half_pos hr_pos')
  obtain ⟨c, hmin, hhalf⟩ := G.exists_highComplexity_represented critical.le M
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos critical.le
  have hfib_pos : 0 < G.fiberWeight c.1 := G.fiberWeight_pos critical.le c.2
  have hfib_lt : G.fiberWeight c.1 < G.totalWeight := by linarith
  have hgap := G.contextualGap_perTerm_le_singleton critical.le hfib_pos hfib_lt
  have hcond_nn : 0 ≤ G.singletonExitConductance c.1 := by
    unfold singletonExitConductance singletonExitFlow
    refine div_nonneg (tsum_nonneg fun t => ?_) (div_nonneg hfib_pos.le hZ_pos.le)
    split_ifs
    · exact G.termExitFlow_nonneg critical.le t
    · exact le_rfl
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 - G.fiberWeight c.1 / G.totalWeight := by
    have : G.fiberWeight c.1 / G.totalWeight ≤ 1 / 2 := (div_le_iff₀ hZ_pos).mpr (by linarith)
    linarith
  have hdiv_le : G.singletonExitConductance c.1 / (1 - G.fiberWeight c.1 / G.totalWeight) ≤ r := by
    calc
      G.singletonExitConductance c.1 / (1 - G.fiberWeight c.1 / G.totalWeight)
          ≤ G.singletonExitConductance c.1 / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hcond_nn (by norm_num) h1m_ge
      _ = 2 * G.singletonExitConductance c.1 := by ring
      _ ≤ 2 * (r / 2) := mul_le_mul_of_nonneg_left (hcoll c.1 c.2 hmin).le (by norm_num)
      _ = r := by ring
  exact hgap.trans ((ENNReal.ofReal_le_ofReal hdiv_le).trans hr_lt.le)

end Hstar.Diffusion.GrammarWeights
