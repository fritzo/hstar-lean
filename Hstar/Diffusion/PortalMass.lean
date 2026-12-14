module

public import Hstar.Diffusion.PCFG
public import Hstar.Markov.OptimalRefresh
import Hstar.Markov.RefreshPhase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity.Finset

/-!
# Portal mass bounds on finite quotients and PCFG slices

For a finite reversible chain `C` with quotient `q : α → β`, a representative
`x` in class `b` is a *portal* when it has positive local exit probability to
another class. The *portal mass* `C.portalMass q hq b` is the conditional
stationary mass of all portals in class `b` — the parameter `a` in the
neutral-trap plus corridor model (`Hstar.Refresh`).

We establish:
1. Exact invariance of `portalMass` under class-dependent reweighting `w ∘ q`
   and tilting `loss ∘ q`.
2. Two-sided bounds relating `portalMass` to the quotient exit probability
   `1 - (C.quotient q hq).kernel b b`.
3. A uniform lower bound for any subcritical PCFG slice containing a compact
   portal (independent of slice cardinality and fiber degeneracy).
4. Exponential collapse of `portalMass` under a size-gap barrier where every
   portal is deeper than a trapped representative, and the resulting entry into
   the rare-portal refresh regime (`Hstar.Refresh.rare`).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α]

/-- Total local probability of leaving the current semantic class in one step. -/
noncomputable def classExitRate (C : ReversibleChain α) (q : α → β) (x : α) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y => q y ≠ q x), C.kernel x y

/-- A representative is a portal when it has positive local class-exit probability. -/
def isPortal (C : ReversibleChain α) (q : α → β) (x : α) : Prop :=
  0 < C.classExitRate q x

theorem classExitRate_nonneg (C : ReversibleChain α) (q : α → β) (x : α) :
    0 ≤ C.classExitRate q x := by
  classical
  exact Finset.sum_nonneg fun y _ => C.kernel_nonneg x y

theorem classExitRate_le_one (C : ReversibleChain α) (q : α → β) (x : α) :
    C.classExitRate q x ≤ 1 := by
  classical
  calc
    C.classExitRate q x ≤ ∑ y, C.kernel x y :=
      Finset.sum_le_univ_sum_of_nonneg (fun y => C.kernel_nonneg x y)
    _ = 1 := C.kernel_sum x

/-- Reweighting by a positive class-dependent weight preserves which
representatives are portals. -/
theorem isPortal_reweight_iff (C : ReversibleChain α) (q : α → β)
    (w : β → ℝ) (hw : ∀ b, 0 < w b) (x : α) :
    (C.reweight (w ∘ q) (fun z => hw (q z))).isPortal q x ↔ C.isPortal q x := by
  classical
  unfold isPortal classExitRate
  have hiff : ∀ y, q y ≠ q x →
      (0 < (C.reweight (w ∘ q) (fun z => hw (q z))).kernel x y ↔ 0 < C.kernel x y) := by
    intro y hne
    have hxy : x ≠ y := fun h => hne (congrArg q h.symm)
    rw [reweight, C.reweightOn_kernel_ne _ _ _ _ _ hxy]
    have hmin : 0 < min (1 : ℝ) (w (q y) / w (q x)) :=
      lt_min zero_lt_one (div_pos (hw _) (hw _))
    exact mul_pos_iff_of_pos_right hmin
  constructor
  · intro h
    obtain ⟨y, hy, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have hpy : 0 < (C.reweight (w ∘ q) (fun z => hw (q z))).kernel x y :=
      lt_of_le_of_ne ((C.reweight (w ∘ q) (fun z => hw (q z))).kernel_nonneg x y) hpos.symm
    exact Finset.sum_pos' (fun z _ => C.kernel_nonneg x z)
      ⟨y, hy, (hiff y (Finset.mem_filter.mp hy).2).mp hpy⟩
  · intro h
    obtain ⟨y, hy, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have hpy : 0 < C.kernel x y := lt_of_le_of_ne (C.kernel_nonneg x y) hpos.symm
    exact Finset.sum_pos' (fun z _ => (C.reweight (w ∘ q) (fun z => hw (q z))).kernel_nonneg x z)
      ⟨y, hy, (hiff y (Finset.mem_filter.mp hy).2).mpr hpy⟩

/-- Tilting by a class-dependent loss preserves which representatives are portals. -/
theorem isPortal_tilt_iff (C : ReversibleChain α) (q : α → β) (loss : β → ℝ) (x : α) :
    (C.tilt (loss ∘ q)).isPortal q x ↔ C.isPortal q x :=
  C.isPortal_reweight_iff q (fun b => Real.exp (-loss b)) (fun _ => Real.exp_pos _) x

variable [Fintype β]

/-- Conditional stationary mass of all portals within class `b`. -/
noncomputable def portalMass (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) : ℝ := by
  classical
  exact (∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x), C.mass x) /
    (C.quotient q hq).mass b

theorem portalMass_nonneg (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) :
    0 ≤ C.portalMass q hq b := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun x _ => (C.mass_pos x).le)
    ((C.quotient q hq).mass_pos b).le

theorem portalMass_le_one (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) :
    C.portalMass q hq b ≤ 1 := by
  classical
  rw [portalMass, div_le_one ((C.quotient q hq).mass_pos b)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => (C.mass_pos x).le)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩

theorem portalMass_pos_iff (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) :
    0 < C.portalMass q hq b ↔ ∃ x, q x = b ∧ C.isPortal q x := by
  classical
  rw [portalMass, div_pos_iff_of_pos_right ((C.quotient q hq).mass_pos b)]
  constructor
  · intro h
    by_contra! hnone
    have hempty : Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hxb, hp⟩
      exact hnone x hxb hp
    rw [hempty, Finset.sum_empty] at h
    exact lt_irrefl 0 h
  · rintro ⟨x, hxb, hp⟩
    exact Finset.sum_pos' (fun y _ => (C.mass_pos y).le)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb, hp⟩, C.mass_pos x⟩

theorem portalMass_ge_of_portal (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) {b : β} {x₀ : α}
    (hx : q x₀ = b) (hp : C.isPortal q x₀) :
    C.mass x₀ / (C.quotient q hq).mass b ≤ C.portalMass q hq b := by
  classical
  refine div_le_div_of_nonneg_right ?_ ((C.quotient q hq).mass_pos b).le
  exact Finset.single_le_sum (fun x _ => (C.mass_pos x).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx, hp⟩)

/-- Exact identity relating quotient exit flow to portal exit rates. -/
theorem quotient_exit_flow_eq (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) :
    (C.quotient q hq).mass b * (1 - (C.quotient q hq).kernel b b) =
      open scoped Classical in
      ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x),
        C.mass x * C.classExitRate q x := by
  classical
  have h1 : (C.quotient q hq).mass b * (1 - (C.quotient q hq).kernel b b) =
      (C.quotient q hq).mass b - (C.quotient q hq).flow b b := by
    rw [mul_sub, mul_one, (C.quotient q hq).mass_mul_kernel]
  rw [h1]
  have hfiber : (C.quotient q hq).mass b - (C.quotient q hq).flow b b =
      ∑ x ∈ Finset.univ.filter (fun x => q x = b), C.mass x * C.classExitRate q x := by
    change ∑ x ∈ Finset.univ.filter (fun x => q x = b), C.mass x -
        ∑ x ∈ Finset.univ.filter (fun x => q x = b),
          ∑ y ∈ Finset.univ.filter (fun y => q y = b), C.flow x y = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxb : q x = b := (Finset.mem_filter.mp hx).2
    rw [classExitRate, Finset.mul_sum]
    have hflow : ∑ y ∈ Finset.univ.filter (fun y => q y ≠ q x), C.mass x * C.kernel x y =
        ∑ y ∈ Finset.univ.filter (fun y => q y ≠ b), C.flow x y := by
      simp only [hxb, C.mass_mul_kernel]
    rw [hflow]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => q y = b) (C.flow x)
    rw [C.flow_sum x] at hpart
    linarith
  rw [hfiber]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  · intro x hx hnot
    have hxb : q x = b := (Finset.mem_filter.mp hx).2
    have hnp : ¬ C.isPortal q x := fun hp =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb, hp⟩)
    have hzero : C.classExitRate q x = 0 :=
      le_antisymm (not_lt.mp hnp) (C.classExitRate_nonneg q x)
    rw [hzero, mul_zero]

/-- Quotient exit probability is bounded above by portal mass times the maximum
local exit rate among portals in the class. -/
theorem quotient_exit_le_portalMass_mul (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) {M : ℝ}
    (hM : ∀ x, q x = b → C.isPortal q x → C.classExitRate q x ≤ M) :
    1 - (C.quotient q hq).kernel b b ≤ C.portalMass q hq b * M := by
  classical
  have hpos := (C.quotient q hq).mass_pos b
  rw [portalMass, div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm,
    C.quotient_exit_flow_eq q hq b, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have ⟨hxb, hp⟩ := (Finset.mem_filter.mp hx).2
  exact mul_le_mul_of_nonneg_left (hM x hxb hp) (C.mass_pos x).le

/-- Unconditional lower bound: portal mass is at least the quotient exit probability. -/
theorem quotient_exit_le_portalMass (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) :
    1 - (C.quotient q hq).kernel b b ≤ C.portalMass q hq b := by
  simpa only [mul_one] using
    C.quotient_exit_le_portalMass_mul q hq b (M := 1) fun x _ _ => C.classExitRate_le_one q x

/-- Converse bound: if every portal in class `b` exits with probability at least `m`,
then quotient exit probability is at least `m * portalMass`. -/
theorem portalMass_mul_le_quotient_exit (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (b : β) {m : ℝ}
    (hm : ∀ x, q x = b → C.isPortal q x → m ≤ C.classExitRate q x) :
    C.portalMass q hq b * m ≤ 1 - (C.quotient q hq).kernel b b := by
  classical
  have hpos := (C.quotient q hq).mass_pos b
  rw [portalMass, div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (1 - _),
    C.quotient_exit_flow_eq q hq b, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have ⟨hxb, hp⟩ := (Finset.mem_filter.mp hx).2
  exact mul_le_mul_of_nonneg_left (hm x hxb hp) (C.mass_pos x).le

/-- Class-dependent reweighting leaves portal mass completely invariant. -/
theorem portalMass_reweight_eq (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (w : β → ℝ) (hw : ∀ b, 0 < w b) (b : β) :
    (C.reweight (w ∘ q) (fun z => hw (q z))).portalMass q hq b = C.portalMass q hq b := by
  classical
  let Z := C.mean (w ∘ q)
  have hZ : 0 < Z := C.mean_pos (w ∘ q) (fun z => hw (q z))
  have hmass : ∀ x, q x = b →
      (C.reweight (w ∘ q) (fun z => hw (q z))).mass x = (w b / Z) * C.mass x := by
    intro x hx
    change C.mass x * w (q x) / Z = _
    rw [hx]; ring
  have hfilter :
      Finset.univ.filter (fun x => q x = b ∧ (C.reweight (w ∘ q) (fun z => hw (q z))).isPortal q x) =
      Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C.isPortal_reweight_iff]
  unfold portalMass
  rw [hfilter]
  have hnum : ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x),
      (C.reweight (w ∘ q) (fun z => hw (q z))).mass x =
      (w b / Z) *
        ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x), C.mass x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => hmass x (Finset.mem_filter.mp hx).2.1
  have hden : ((C.reweight (w ∘ q) (fun z => hw (q z))).quotient q hq).mass b =
      (w b / Z) * (C.quotient q hq).mass b := by
    change ∑ x ∈ Finset.univ.filter (fun x => q x = b),
        (C.reweight (w ∘ q) (fun z => hw (q z))).mass x =
      (w b / Z) * ∑ x ∈ Finset.univ.filter (fun x => q x = b), C.mass x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => hmass x (Finset.mem_filter.mp hx).2
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (div_pos (hw b) hZ).ne'

/-- Class-dependent tilting leaves portal mass completely invariant. -/
theorem portalMass_tilt_eq (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (loss : β → ℝ) (b : β) :
    (C.tilt (loss ∘ q)).portalMass q hq b = C.portalMass q hq b :=
  C.portalMass_reweight_eq q hq (fun b => Real.exp (-loss b)) (fun _ => Real.exp_pos _) b

/-- Upper bound on portal mass from a representative in the same class. -/
theorem portalMass_le_of_rep (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) {b : β} {x₀ : α} (hx : q x₀ = b) :
    C.portalMass q hq b ≤
      (open scoped Classical in
        ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ C.isPortal q x), C.mass x) /
        C.mass x₀ := by
  classical
  have hle : C.mass x₀ ≤ (C.quotient q hq).mass b :=
    Finset.single_le_sum (fun x _ => (C.mass_pos x).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx⟩)
  exact div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun x _ => (C.mass_pos x).le) (C.mass_pos x₀) hle

end Hstar.ReversibleChain

namespace Hstar.Diffusion.GrammarWeights

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

/-- Maximum leaf weight of a grammar. -/
def maxLeaf (G : GrammarWeights) : ℝ := max G.s (max G.k G.j)

/-- Minimum leaf weight of a grammar. -/
def minLeaf (G : GrammarWeights) : ℝ := min G.s (min G.k G.j)

theorem maxLeaf_pos (G : GrammarWeights) : 0 < G.maxLeaf :=
  lt_of_lt_of_le G.s_pos (le_max_left _ _)

theorem minLeaf_pos (G : GrammarWeights) : 0 < G.minLeaf :=
  lt_min G.s_pos (lt_min G.k_pos G.j_pos)

theorem weight_le_maxLeaf (G : GrammarWeights) (t : Term) :
    G.weight t ≤ G.maxLeaf * (G.app * G.maxLeaf) ^ t.appCount := by
  induction t with
  | s =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact le_max_left G.s (max G.k G.j)
  | k =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact (le_max_left G.k G.j).trans (le_max_right G.s _)
  | j =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact (le_max_right G.k G.j).trans (le_max_right G.s _)
  | app f x ihf ihx =>
    simp only [weight, Term.appCount]
    have hmul := mul_le_mul ihf ihx (G.weight_pos x).le
      (mul_nonneg G.maxLeaf_pos.le (pow_nonneg (mul_nonneg G.app_pos.le G.maxLeaf_pos.le) _))
    have h1 := mul_le_mul_of_nonneg_left hmul G.app_pos.le
    calc
      G.app * (G.weight f * G.weight x) ≤
          G.app * (G.maxLeaf * (G.app * G.maxLeaf) ^ f.appCount *
            (G.maxLeaf * (G.app * G.maxLeaf) ^ x.appCount)) := h1
      _ = G.maxLeaf * (G.app * G.maxLeaf) ^ (f.appCount + x.appCount + 1) := by
        rw [pow_succ, pow_add]; ring

theorem minLeaf_le_weight (G : GrammarWeights) (t : Term) :
    G.minLeaf * (G.app * G.minLeaf) ^ t.appCount ≤ G.weight t := by
  induction t with
  | s =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact min_le_left G.s (min G.k G.j)
  | k =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact (min_le_right G.s _).trans (min_le_left G.k G.j)
  | j =>
    simp only [weight, Term.appCount, pow_zero, mul_one]
    exact (min_le_right G.s _).trans (min_le_right G.k G.j)
  | app f x ihf ihx =>
    simp only [weight, Term.appCount]
    have hmul := mul_le_mul ihf ihx
      (mul_nonneg G.minLeaf_pos.le (pow_nonneg (mul_nonneg G.app_pos.le G.minLeaf_pos.le) _))
      (G.weight_pos f).le
    have h1 := mul_le_mul_of_nonneg_left hmul G.app_pos.le
    calc
      G.minLeaf * (G.app * G.minLeaf) ^ (f.appCount + x.appCount + 1) =
          G.app * (G.minLeaf * (G.app * G.minLeaf) ^ f.appCount *
            (G.minLeaf * (G.app * G.minLeaf) ^ x.appCount)) := by
        rw [pow_succ, pow_add]; ring
      _ ≤ G.app * (G.weight f * G.weight x) := h1

/-- Uniform compact-portal lower bound for any subcritical (or critical) PCFG:
if class `b` contains a portal `x₀`, then its portal mass in any finite slice
`read : α ↪ Term` (with any class-dependent tilt `loss ∘ q`) is bounded below
by `G.weight (read x₀) / (2 * G.leafWeight)`, independently of the slice size
and fiber degeneracy. -/
theorem portalMass_ge_of_subcritical_portal (G : GrammarWeights)
    (hcrit : 4 * G.app * G.leafWeight ≤ 1)
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (loss : β → ℝ) {b : β} {x₀ : α}
    (hx : q x₀ = b) (hp : (G.leafWalk read).isPortal q x₀) :
    G.weight (read x₀) / (2 * G.leafWeight) ≤
      ((G.leafWalk read).tilt (loss ∘ q)).portalMass q hq b := by
  rw [(G.leafWalk read).portalMass_tilt_eq q hq loss b]
  refine le_trans ?_ ((G.leafWalk read).portalMass_ge_of_portal q hq hx hp)
  have hquot : (((G.leafWalk read).quotient q hq).mass b) ≤ 1 := by
    calc
      (((G.leafWalk read).quotient q hq).mass b) ≤ ∑ c, ((G.leafWalk read).quotient q hq).mass c :=
        Finset.single_le_sum (fun c _ => (((G.leafWalk read).quotient q hq).mass_pos c).le)
          (Finset.mem_univ b)
      _ = 1 := ((G.leafWalk read).quotient q hq).mass_sum
  have hpart : G.partition read ≤ 2 * G.leafWeight := by
    have hsub : Finset.univ.image read ⊆ Term.depthTerms ((Finset.univ.image read).sup Term.depth) := by
      intro t ht
      exact Term.mem_depthTerms.mpr (Finset.le_sup ht)
    calc
      G.partition read = ∑ t ∈ Finset.univ.image read, G.weight t := by
        unfold partition
        rw [Finset.sum_image (fun _ _ _ _ h => read.injective h)]
      _ ≤ ∑ t ∈ Term.depthTerms ((Finset.univ.image read).sup Term.depth), G.weight t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => (G.weight_pos t).le)
      _ ≤ 2 * G.leafWeight := G.depthPartition_le hcrit _
  have hmass : G.weight (read x₀) / (2 * G.leafWeight) ≤ (G.leafWalk read).mass x₀ := by
    rw [G.leafWalk_mass]
    exact div_le_div_of_nonneg_left (G.weight_pos _).le (G.partition_pos read) hpart
  calc
    G.weight (read x₀) / (2 * G.leafWeight) ≤ (G.leafWalk read).mass x₀ := hmass
    _ = (G.leafWalk read).mass x₀ / 1 := (div_one _).symm
    _ ≤ (G.leafWalk read).mass x₀ / ((G.leafWalk read).quotient q hq).mass b :=
      div_le_div_of_nonneg_left ((G.leafWalk read).mass_pos x₀).le
        (((G.leafWalk read).quotient q hq).mass_pos b) hquot

/-- Exponential portal-mass collapse under a size-gap barrier: when every portal
in class `b` has `appCount ≥ m + d` (for a contracting grammar `G.app * G.maxLeaf ≤ 1`),
at most `P` portals exist in class `b`, and class `b` contains a representative `x_trap`,
the portal mass decays exponentially in `d` as `(G.app * G.maxLeaf) ^ d`,
uniformly across all class-dependent tilts `loss ∘ q`. -/
theorem portalMass_le_of_size_gap (G : GrammarWeights)
    (hcontract : G.app * G.maxLeaf ≤ 1)
    (read : α ↪ Term) (q : α → β) (hq : Function.Surjective q)
    (loss : β → ℝ) {b : β} {x_trap : α} {m d P : ℕ}
    (hx : q x_trap = b)
    (hgap : ∀ x, q x = b → (G.leafWalk read).isPortal q x → m + d ≤ (read x).appCount)
    (hcard : (open scoped Classical in
      (Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x)).card) ≤ P) :
    ((G.leafWalk read).tilt (loss ∘ q)).portalMass q hq b ≤
      ((P : ℝ) * G.maxLeaf * (G.app * G.maxLeaf) ^ m / G.weight (read x_trap)) *
        (G.app * G.maxLeaf) ^ d := by
  classical
  rw [(G.leafWalk read).portalMass_tilt_eq q hq loss b]
  refine ((G.leafWalk read).portalMass_le_of_rep q hq hx).trans ?_
  have hpart := G.partition_pos read
  have hratio :
      (∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
          (G.leafWalk read).mass x) / (G.leafWalk read).mass x_trap =
      (∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
          G.weight (read x)) / G.weight (read x_trap) := by
    simp only [G.leafWalk_mass, mass]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hpart.ne']
  rw [hratio]
  have hsum :
      ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
        G.weight (read x) ≤
      (P : ℝ) * (G.maxLeaf * (G.app * G.maxLeaf) ^ (m + d)) := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
          G.weight (read x) ≤
        ∑ _x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
          (G.maxLeaf * (G.app * G.maxLeaf) ^ (m + d)) := by
        refine Finset.sum_le_sum fun x hx' => ?_
        have ⟨hxb, hp⟩ := (Finset.mem_filter.mp hx').2
        refine (G.weight_le_maxLeaf (read x)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (mul_nonneg G.app_pos.le G.maxLeaf_pos.le) hcontract (hgap x hxb hp))
          G.maxLeaf_pos.le
      _ = ((Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x)).card : ℝ) *
            (G.maxLeaf * (G.app * G.maxLeaf) ^ (m + d)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P : ℝ) * (G.maxLeaf * (G.app * G.maxLeaf) ^ (m + d)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg G.maxLeaf_pos.le (pow_nonneg (mul_nonneg G.app_pos.le G.maxLeaf_pos.le) _))
  calc
    (∑ x ∈ Finset.univ.filter (fun x => q x = b ∧ (G.leafWalk read).isPortal q x),
        G.weight (read x)) / G.weight (read x_trap) ≤
      ((P : ℝ) * (G.maxLeaf * (G.app * G.maxLeaf) ^ (m + d))) / G.weight (read x_trap) :=
      div_le_div_of_nonneg_right hsum (G.weight_pos _).le
    _ = ((P : ℝ) * G.maxLeaf * (G.app * G.maxLeaf) ^ m / G.weight (read x_trap)) *
          (G.app * G.maxLeaf) ^ d := by
      rw [pow_add]; ring

end Hstar.Diffusion.GrammarWeights

namespace Hstar.Refresh

/-- Exponentially collapsing portal mass `a n ≤ C * ρ ^ n` (`0 ≤ ρ < 1`)
forces `a n * n ^ 2 → 0`, placing the chain in the rare-portal refresh regime
where the optimal refresh rate converges to `1 / 2` and `a n * cost → 4`. -/
theorem rare_of_exponential_collapse {a : ℕ → ℝ} {C ρ : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < a n) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hbound : ∀ᶠ n in atTop, a n ≤ C * ρ ^ n) :
    Tendsto (fun n : ℕ => optimal n (a n)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => a n * cost n (a n) (optimal n (a n))) atTop (𝓝 4) := by
  apply rare hpos
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hρ₀ hρ₁
  have hupper : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ 2 * ρ ^ n)) atTop (𝓝 0) := by
    simpa using hpow.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hpos] with n hn
    positivity
  · filter_upwards [hbound] with n hn
    calc
      a n * (n : ℝ) ^ 2 ≤ (C * ρ ^ n) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = C * ((n : ℝ) ^ 2 * ρ ^ n) := by ring

end Hstar.Refresh
