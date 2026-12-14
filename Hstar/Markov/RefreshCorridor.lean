module

public import Hstar.Markov.NonBacktracking
public import Mathlib.Data.ZMod.Basic

/-!
# Hitting times on a refreshed non-backtracking cycle

Distance is measured along the incoming direction. Refresh consumes a step
and redraws that direction uniformly at the current vertex.
-/

@[expose] public noncomputable section

namespace Hstar

namespace OracleKernel.IsHittingSolution

variable {X : Type*} [Fintype X] {K : OracleKernel X} {S : Set X} {f g : X → ℝ}

private theorem compare (hf : K.IsHittingSolution S f) (hg : K.IsHittingSolution S g)
    (x : X) : f x ≤ g x := by
  by_contra! h
  let t := (f x - g x) / (|g x| + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  let d i := f i - (1 + t) * g i
  have hx : 0 < d x := by
    have e : t * (|g x| + 1) = f x - g x := div_mul_cancel₀ _ (by positivity)
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (g x)) ht.le]
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d ⟨x, Finset.mem_univ x⟩
  by_cases hs : i ∈ S
  · have := hx.trans_le (hi x (Finset.mem_univ _))
    simp [d, hf.1 i hs, hg.1 i hs] at this
  have hb : ∑ j, K.step i j * d j ≤ d i := by
    calc
      _ ≤ ∑ j, K.step i j * d i := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (K.nonneg ..)
      _ = _ := by rw [← Finset.sum_mul, K.row_sum, one_mul]
  simp only [d, mul_sub, mul_left_comm (K.step i _) (1 + t), Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hb
  rw [hf.2 i hs, hg.2 i hs] at hb
  linarith

/-- A finite first-step system with a solution has exactly one solution. -/
theorem unique (hf : K.IsHittingSolution S f) (hg : K.IsHittingSolution S g) : f = g :=
  funext fun x => le_antisymm (compare hf hg x) (compare hg hf x)

end OracleKernel.IsHittingSolution

namespace Refresh

open ReversibleChain

/-- Time to hit zero at directed distance d on a cycle of circumference m. -/
def travel (m r d : ℝ) := d * (2 * (1 - r) + r * (m - d)) / ((1 - r) * (2 - r))

/-- Cost of traversing half a cycle. -/
def corridor (n r : ℝ) := n / (1 - r) + n * (n - 1) * r / ((1 - r) * (2 - r))

private theorem recurrence (m r d : ℝ) (hr : r < 1) :
    travel m r d = 1 + ((1 - r) * travel m r (d - 1) +
      r * ((travel m r d + travel m r (m - d)) / 2)) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  unfold travel
  field_simp
  ring

section

variable {N : ℕ} [NeZero N] (hN : 3 ≤ N)

private theorem adjacent (e : (cycleChain N hN).PositiveEdge) :
    e.val.2 = e.val.1 + 1 ∨ e.val.2 = e.val.1 - 1 := by
  by_contra h
  have hp := e.property
  simp [cycleChain, h] at hp

omit [NeZero N] in
include hN in
private theorem distinct (x : ZMod N) : x + 1 ≠ x - 1 := by
  intro h
  have he : (2 : ZMod N) = 0 := by linear_combination h
  have hd := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using he)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- The directed distance as an element of the cyclic group. -/
def remaining (e : (cycleChain N hN).PositiveEdge) : ZMod N :=
  if e.val.2 = e.val.1 + 1 then -e.val.2 else e.val.2

private theorem motion (e z : (cycleChain N hN).PositiveEdge)
    (hp : (cycleChain N hN).nonBacktrackingKernel.step e z ≠ 0) :
    remaining hN z = remaining hN e - 1 := by
  classical
  have hu (w : ZMod N) : (cycleChain N hN).kernel e.val.2 w = 0 ∨
      (cycleChain N hN).kernel e.val.2 w = ((2 : ℕ) : ℝ)⁻¹ := by
    rw [cycleChain_kernel]
    split <;> norm_num
  rw [nonBacktrackingKernel_eq_hashimoto_div _ le_rfl e z hu] at hp
  have hh : e.val.2 = z.val.1 ∧ e.val.1 ≠ z.val.2 := by
    by_contra h
    simp [hashimoto, h] at hp
  obtain ⟨hc, hn⟩ := hh
  unfold remaining
  split_ifs with hz he he
  · rw [hz, ← hc]; ring
  · have hb := (adjacent hN e).resolve_left he
    exact False.elim (hn (by rw [hz, ← hc, hb]; ring))
  · have hb := (adjacent hN z).resolve_left hz
    exact False.elim (hn (by rw [hb, ← hc, he]; ring))
  · rw [(adjacent hN z).resolve_left hz, ← hc]

private theorem redraw (e : (cycleChain N hN).PositiveEdge) (f : ZMod N → ℝ) :
    ∑ z, ((cycleChain N hN).edgeRefreshKernel id Function.surjective_id).step e z *
        f (remaining hN z) = (f (remaining hN e) + f (-remaining hN e)) / 2 := by
  classical
  let x := e.val.2
  let a := cycleFwdEdge N hN (x - 1)
  let b := cycleBwdEdge N hN (x + 1)
  let P := (cycleChain N hN).edgeRefreshKernel id Function.surjective_id
  have hab : a ≠ b := fun he => distinct hN x (congrArg (fun z => z.val.1) he.symm)
  have support (g : (cycleChain N hN).PositiveEdge → ℝ) :
      ∑ z, P.step e z * g z = P.step e a * g a + P.step e b * g b := by
    rw [← Finset.sum_pair hab (f := fun z => P.step e z * g z)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have ne : x ≠ z.val.2 := by
      intro he
      apply hz
      rcases adjacent hN z with hf | hb
      · have h : z = a := Subtype.ext (Prod.ext
          (show z.val.1 = x - 1 by rw [he, hf]; ring)
          (show z.val.2 = x - 1 + 1 by rw [he]; ring))
        simp [h]
      · have h : z = b := Subtype.ext (Prod.ext
          (show z.val.1 = x + 1 by rw [he, hb]; ring)
          (show z.val.2 = x + 1 - 1 by rw [he]; ring))
        simp [h]
    simp [P, edgeRefreshKernel, show e.val.2 ≠ z.val.2 from ne]
  have eq : P.step e a = P.step e b := by
    simp [P, edgeRefreshKernel, edgeFlowMass, a, b, cycleFwdEdge, cycleBwdEdge, cycleChain]
  have ht := support (fun _ => 1)
  simp only [mul_one, P.row_sum, eq] at ht
  have ha : remaining hN a = -x := by simp [remaining, a, cycleFwdEdge]
  have hb : remaining hN b = x := by
    have ne : x + 1 - 1 ≠ x + 1 + 1 := (distinct hN (x + 1)).symm
    simp only [remaining, b, cycleBwdEdge, ite_eq_right ne]
    ring
  rw [support (fun z => f (remaining hN z)), ha, hb, eq,
    show P.step e b = 1 / 2 by linarith]
  change _ = (f (if _ then -x else x) + f (-(if _ then -x else x))) / 2
  split
  · rw [neg_neg]; ring
  · ring

/-- The exact hitting-time function, including the target. -/
def cycleTime (r : ℝ) (e : (cycleChain N hN).PositiveEdge) :=
  travel N r (ZMod.val (remaining hN e))

theorem cycle_solution {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    ((cycleChain N hN).nonBacktrackingRefreshKernel id Function.surjective_id r hr hu.le).IsHittingSolution
      {e | e.val.2 = 0} (cycleTime hN r) := by
  constructor
  · intro e he
    change e.val.2 = 0 at he
    simp [cycleTime, remaining, he, travel]
  intro e he
  change e.val.2 ≠ 0 at he
  let C := cycleChain N hN
  let d : ZMod N := remaining hN e
  have hd : d ≠ 0 := by unfold d remaining; split <;> simp [he]
  have : NeZero d := ⟨hd⟩
  have hv := ZMod.val_pos.mpr hd
  have hm : ∑ z, C.nonBacktrackingKernel.step e z * cycleTime hN r z =
      travel N r ((d.val : ℝ) - 1) := by
    conv_rhs => rw [← one_mul (travel ..), ← C.nonBacktrackingKernel.row_sum e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : C.nonBacktrackingKernel.step e z = 0
    · rw [h, zero_mul, zero_mul]
    have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
    unfold cycleTime
    rw [motion hN e z h, ZMod.val_sub (show (1 : ZMod N).val ≤ d.val by omega),
      h1, Nat.cast_sub hv, Nat.cast_one, C.nonBacktrackingKernel.row_sum]
  have hf := redraw hN e (fun x => travel N r x.val)
  change ∑ z, _ * cycleTime hN r z = (travel N r d.val + travel N r (ZMod.val (-d))) / 2 at hf
  rw [ZMod.val_neg_of_ne_zero d, Nat.cast_sub (ZMod.val_lt d).le] at hf
  simp only [nonBacktrackingRefreshKernel, OracleKernel.mix, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hm, hf]
  exact recurrence _ _ _ hu

end

/-- Exact traversal cost from the antipode in either orientation. -/
theorem midpoint {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n)
    {r : ℝ} (hu : r < 1)
    (e : (cycleChain (2 * n) (by omega)).PositiveEdge) (he : e.val.2 = n) :
    cycleTime (N := 2 * n) (by omega) r e = corridor n r := by
  have hv : (n : ZMod (2 * n)).val = n := ZMod.val_natCast_of_lt (by omega)
  have hm : -(n : ZMod (2 * n)) = n := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa [two_mul] using ZMod.natCast_self (2 * n)
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  simp only [cycleTime, remaining, he, hm, ite_self, hv, travel, corridor,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

end Refresh
end Hstar
