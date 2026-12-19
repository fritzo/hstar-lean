module

public import Hstar.Inference.Discrete
public import Hstar.Inference.MissingMass
public import Hstar.Inference.RSA.Stability
import Hstar.Inference.RSA.Truncation

/-!
# Depth-independent error against an infinite listener

Exhaust the reference space while keeping the chosen cache fixed.
At each depth pass the same finite estimate through the discrete limit.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Hstar.Inference.RSA

variable {I J W U : Type*} [DecidableEq I] [DecidableEq J]

private def cut (s : Finset I) (p : I → ℝ) (i : I) : ℝ := if i ∈ s then p i else 0

private def run (p : I → ℝ) (v : J → ℝ) (A : I → J → ℝ) (k : ℕ) :=
  (Discrete.step 1 p v)^[k] (Discrete.condition p A)

variable [Fintype W] [Fintype U]

omit [DecidableEq J] in
private theorem restrict_column (s : Finset I) (e : W → I)
    (sum : ∀ f : I → ℝ, ∑ i ∈ s, f i = ∑ w, f (e w))
    (mem : ∀ w, e w ∈ s) (p : I → ℝ) (A : I → J → ℝ) (w : W) (j : J) :
    Discrete.condition (cut s p) A (e w) j =
      Discrete.condition (p ∘ e) (fun i => A (e i)) w j := by
  unfold Discrete.condition
  rw [tsum_eq_sum (s := s) (fun i hi => by simp [cut, hi]), sum, tsum_fintype]
  simp only [cut, mem, ite_true, Function.comp_apply]

private theorem restrict_run (s : Finset I) (t : Finset J) (e : W → I) (g : U → J)
    (sw : ∀ f : I → ℝ, ∑ i ∈ s, f i = ∑ w, f (e w))
    (su : ∀ f : J → ℝ, ∑ j ∈ t, f j = ∑ u, f (g u))
    (mw : ∀ w, e w ∈ s) (mu : ∀ u, g u ∈ t)
    {p : I → ℝ} (pp : ∀ i, 0 < p i) (v : J → ℝ) (A : I → J → ℝ) (k : ℕ) :
    let B := fun w u => A (e w) (g u)
    (fun w u => run (cut s p) (cut t v) A k (e w) (g u)) =
      (listenerStep 1 (p ∘ e) (v ∘ g))^[k] (scaledListener B (Real.log ∘ (p ∘ e))) := by
  intro B
  induction k with
  | zero =>
    funext w u
    simp only [run, Function.iterate_zero, id_eq, restrict_column s e sw mw]
    simp only [Discrete.condition, tsum_fintype, scaledListener, B, Function.comp_apply,
      Real.exp_log (pp _)]
    simp only [mul_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← Discrete.step_finite]
    funext w u
    unfold run
    rw [Function.iterate_succ_apply']
    simp only [Discrete.step, restrict_column s e sw mw]
    generalize (Discrete.step 1 (cut s p) (cut t v))^[k] (Discrete.condition (cut s p) A) = Z
    have h' (M : W → J → ℝ) :
        Discrete.condition (p ∘ e) M w (g u) =
          Discrete.condition (p ∘ e) (fun i j => M i (g j)) w u := rfl
    rw [h']
    have hh (i : W) (j : U) := restrict_column t g su mu v (Discrete.power 1 Z) j (e i)
    simp_rw [hh]
    rfl

/-- A summable tail cost, relative to the actual retained weight. -/
def discreteCost (lo hi : ℝ) (p : I → ℝ) (s : Finset I) : ℝ :=
  (hi / lo) ^ 2 * (missing p s / ∑ i ∈ s, p i)

private theorem cost_le (lo hi : ℝ) (s S : Finset I) (hs : s ⊆ S)
    {p : I → ℝ} (hp : Summable p) (pp : ∀ i, 0 < p i) :
    tailCost lo hi (fun i : S => p i) (s.subtype (· ∈ S)) ≤ discreteCost lo hi p s := by
  let r := s.subtype (· ∈ S)
  have eq : ∑ i ∈ r, p i.val = ∑ i ∈ s, p i := Finset.sum_subtype_of_mem p hs
  have sub := hp.sum_le_tsum S fun i _ => (pp i).le
  rw [← Finset.sum_coe_sort, ← Finset.sum_add_sum_compl r, eq] at sub
  unfold tailCost discreteCost missing
  rw [eq]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun i _ => (pp i).le)) (sq_nonneg _)

variable {A : I → J → ℝ} {p : I → ℝ} {v : J → ℝ} {lo hi : ℝ}

private theorem compare (hl : 0 < lo)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (hp : Summable p) (hv : Summable v) (pp : ∀ i, 0 < p i) (pv : ∀ j, 0 < v j)
    {s S : Finset I} {t T : Finset J} (hs : s ⊆ S) (ht : t ⊆ T)
    (k : ℕ) {i j : I} {u : J} (mi : i ∈ s) (mj : j ∈ s) (mu : u ∈ t) :
    let c := 1 - lo / hi
    |logOdds (run (cut S p) (cut T v) A k) i j u -
      logOdds (run (cut s p) (cut t v) A k) i j u| ≤
      (discreteCost lo hi v t + c * discreteCost lo hi p s) / (1 - c ^ 2) := by
  intro c
  let r := s.subtype (· ∈ S)
  let l := t.subtype (· ∈ T)
  let a : r := ⟨⟨i, hs mi⟩, Finset.mem_subtype.mpr mi⟩
  let b : r := ⟨⟨j, hs mj⟩, Finset.mem_subtype.mpr mj⟩
  let z : l := ⟨⟨u, ht mu⟩, Finset.mem_subtype.mpr mu⟩
  let : Nonempty S := ⟨a.val⟩
  let : Nonempty T := ⟨z.val⟩
  let : Nonempty r := ⟨a⟩
  let : Nonempty l := ⟨z⟩
  have big := restrict_run S T (fun w : S => w.val) (fun x : T => x.val)
    (fun f => (Finset.sum_coe_sort S f).symm) (fun f => (Finset.sum_coe_sort T f).symm)
    (fun w => w.property) (fun x => x.property) pp v A k
  have small := restrict_run s t (fun w : r => w.val.val) (fun x : l => x.val.val)
    (fun f => ((Finset.sum_coe_sort r (fun w : S => f w)).trans
      (Finset.sum_subtype_of_mem f hs)).symm)
    (fun f => ((Finset.sum_coe_sort l (fun x : T => f x)).trans
      (Finset.sum_subtype_of_mem f ht)).symm)
    (fun w => Finset.mem_subtype.mp w.property) (fun x => Finset.mem_subtype.mp x.property) pp v A k
  have h := truncation_uniform hl (A := fun w : S => fun x : T => A w x)
    (fun w x => lower w x) (fun w x => upper w x) (fun w => pp w) (fun x => pv x) r l k a b z
  dsimp only at h big small
  change |logOdds (fun w : S => fun x : T => run (cut S p) (cut T v) A k w x) a b z -
    logOdds (fun w : r => fun x : l => run (cut s p) (cut t v) A k w.val x.val) a b z| ≤ _
  rw [big, small]
  have lh := (lower i u).trans (upper i u)
  have hh := hl.trans_le lh
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one hh).mpr lh)
  have hlt : c < 1 := sub_lt_self _ (div_pos hl hh)
  have hd : 0 < 1 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc zero_le_one).mpr hlt |>.trans_eq (one_pow 2))
  exact h.trans (div_le_div_of_nonneg_right (add_le_add (cost_le lo hi t T ht hv pv)
    (mul_le_mul_of_nonneg_left (cost_le lo hi s S hs hp pp) hc)) hd.le)

omit [DecidableEq I] in
private theorem exhaust [Countable I] [Nonempty I] (s : Finset I) :
    ∃ S : ℕ → Finset I, (∀ n, s ⊆ S n) ∧ ∀ i, ∀ᶠ n in atTop, i ∈ S n := by
  classical
  obtain ⟨f, hf⟩ := (Set.countable_univ (α := I)).exists_eq_range Set.univ_nonempty
  refine ⟨fun n => s ∪ (Finset.range n).image f, fun _ => Finset.subset_union_left, ?_⟩
  intro i
  obtain ⟨k, rfl⟩ := (show i ∈ Set.range f by rw [← hf]; trivial)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))

omit [DecidableEq I] [DecidableEq J] in
/-- Compare the infinite listener with a finite subtable at every depth.
A common strictly positive lower bound is needed here, in addition to the
pointwise positivity used for fixed-depth convergence. -/
theorem discrete_uniform [Countable I] [Countable J] (hl : 0 < lo) (hu : hi ≤ 1)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (hp : Summable p) (hv : Summable v) (pp : ∀ i, 0 < p i) (pv : ∀ j, 0 < v j)
    (s : Finset I) (t : Finset J) (k : ℕ) (i j : s) (u : t) :
    let c := 1 - lo / hi
    let B := fun w : s => fun x : t => A w x
    let q := fun w : s => p w
    let g := fun x : t => v x
    |logOdds ((Discrete.step 1 p v)^[k] (Discrete.condition p A)) i j u -
      logOdds ((listenerStep 1 q g)^[k] (scaledListener B (Real.log ∘ q))) i j u| ≤
      (discreteCost lo hi v t + c * discreteCost lo hi p s) / (1 - c ^ 2) := by
  classical
  intro c B q g
  let : Nonempty I := ⟨i⟩
  let : Nonempty J := ⟨u⟩
  obtain ⟨S, hs, coverS⟩ := exhaust s
  obtain ⟨T, ht, coverT⟩ := exhaust t
  have scores : Discrete.Scores (fun _ => A) A :=
    ⟨fun _ w x => ⟨hl.le.trans (lower w x), (upper w x).trans hu⟩,
      fun w x => hl.trans_le (lower w x), fun _ _ => tendsto_const_nhds⟩
  have lim := Discrete.listener_limit zero_lt_one
    (Discrete.truncation (fun w => (pp w).le) hp S coverS)
    (Discrete.truncation (fun x => (pv x).le) hv T coverT) pp pv scores k
  have logs (w : I) := (lim.point w u).log (lim.positive w u).ne'
  have small := restrict_run s t (fun w : s => w.val) (fun x : t => x.val)
    (fun f => (Finset.sum_coe_sort s f).symm) (fun f => (Finset.sum_coe_sort t f).symm)
    (fun w => w.property) (fun x => x.property) pp v A k
  have eq : logOdds ((listenerStep 1 q g)^[k] (scaledListener B (Real.log ∘ q))) i j u =
      logOdds (run (cut s p) (cut t v) A k) i j u :=
    congrArg (fun L => logOdds L i j u) small.symm
  rw [eq]
  exact le_of_tendsto (((logs i).sub (logs j)).sub_const _).abs (Eventually.of_forall fun n =>
    compare hl lower upper hp hv pp pv (hs n) (ht n) k i.property j.property u.property)

end Hstar.Inference.RSA
