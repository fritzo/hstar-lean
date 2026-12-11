module

public import Hstar.ForMathlib.MarkovTwist

/-!
# Boundary leakage and representative-dependent transitions

On a three-state reversible star, the center leads to one of two stopping
boundaries. Giving the failure boundary even a small positive value can
overwhelm the rare transition to success. The same star distinguishes a
stationary-flow quotient from a walk started at a chosen representative.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.TwistExample

open ReversibleChain

noncomputable def starMass (d : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then 1 / 2 else if x = 1 then d / 2 else (1 - d) / 2

noncomputable def starRow (d : ℝ) (x y : Fin 3) : ℝ :=
  if x = 0 then if y = 1 then d else if y = 2 then 1 - d else 0
  else if y = 0 then 1 else 0

/-- A reversible chain whose first move from the center (state zero)
successfully stops with probability `d` and fails otherwise. -/
noncomputable def star (d : ℝ) (hd : 0 < d) (hd' : d < 1) : ReversibleChain (Fin 3) :=
  ReversibleChain.ofKernel (starMass d) (starRow d)
    (by intro x; fin_cases x <;> norm_num [starMass] <;> linarith)
    (by norm_num [starMass, Fin.sum_univ_three]; ring)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [starRow] <;> linarith)
    (by intro x; fin_cases x <;> norm_num [starRow, Fin.sum_univ_three])
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [starMass, starRow] <;> ring)

private theorem star_kernel (d : ℝ) (hd : 0 < d) (hd' : d < 1) (x y : Fin 3) :
    (star d hd hd').kernel x y = starRow d x y :=
  by
    unfold star ReversibleChain.kernel ReversibleChain.ofKernel
    exact mul_div_cancel_left₀ _ ((star d hd hd').mass_pos x).ne'

/-- Boundary values are one at success, and `η` at failure. The center
is assigned the exact committor value `d`. -/
noncomputable def boundaryPotential (d η : ℝ) (x : Fin 3) : ℝ :=
  if x = 0 then d else if x = 1 then 1 else η

theorem star_equilibrium (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    (star d hd hd').IsEquilibrium {1} {2} (boundaryPotential d 0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    norm_num [boundaryPotential]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    norm_num [boundaryPotential]
  · intro x hx
    fin_cases x
    · norm_num [boundaryPotential, star_kernel, starRow, Fin.sum_univ_three]
    · exact (hx (Or.inl rfl)).elim
    · exact (hx (Or.inr rfl)).elim

theorem boundaryPotential_pos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (x : Fin 3) :
    0 < boundaryPotential d η x := by
  unfold boundaryPotential
  split
  · exact hd
  · split
    · norm_num
    · exact hη

/-- With no leakage, the surviving outgoing row has exactly one option. -/
theorem star_pruned_success (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    (star d hd hd').kernel 0 1 * boundaryPotential d 0 1 /
      (star d hd hd').twistAverage (boundaryPotential d 0) 0 = 1 := by
  simp [ReversibleChain.twistAverage, star_kernel, starRow, boundaryPotential, Fin.sum_univ_three, hd.ne']

theorem star_leaky_success (d η : ℝ) (hd : 0 < d) (hd' : d < 1) (hη : 0 < η) :
    ((star d hd hd').twist (boundaryPotential d η) (boundaryPotential_pos hd hη)).kernel 0 1 =
      d / (d + (1 - d) * η) := by
  rw [ReversibleChain.twist_kernel]
  norm_num [ReversibleChain.twistAverage, star_kernel, starRow, boundaryPotential, Fin.sum_univ_three]

/-- A leakage of size `η` can reduce unit first-episode success to at
most `η`, though the values on the positive support are exact. -/
theorem exists_small_leakage {η : ℝ} (hη : 0 < η) :
    ∃ (C : ReversibleChain (Fin 3)) (h g : Fin 3 → ℝ) (gp : ∀ x, 0 < g x),
      C.IsEquilibrium {1} {2} h ∧ h 2 = 0 ∧ g 2 = η ∧ (∀ x, 0 < h x → g x = h x) ∧
      C.kernel 0 1 * h 1 / C.twistAverage h 0 = 1 ∧ (C.twist g gp).kernel 0 1 ≤ η := by
  let d : ℝ := η ^ 2 / (1 + η ^ 2)
  have hd : 0 < d := by positivity
  have hd' : d < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  refine ⟨star d hd hd', boundaryPotential d 0, boundaryPotential d η, boundaryPotential_pos hd hη,
    star_equilibrium d hd hd', by norm_num [boundaryPotential], by norm_num [boundaryPotential],
    ?_, star_pruned_success d hd hd', ?_⟩
  · intro x hx
    fin_cases x
    · rfl
    · rfl
    · norm_num [boundaryPotential] at hx
  · rw [star_leaky_success d η hd hd' hη]
    have relation : d * (1 + η ^ 2) = η ^ 2 := div_mul_cancel₀ _ (by positivity)
    have eq : d / (d + (1 - d) * η) = η / (1 + η) := by
      have denom : 0 < d + (1 - d) * η := add_pos hd (mul_pos (sub_pos.mpr hd') hη)
      field_simp [denom.ne']
      nlinarith
    rw [eq]
    apply (div_le_iff₀ (by positivity : 0 < 1 + η)).mpr
    nlinarith

theorem boundaryPotential_unit (d : ℝ) (hd : 0 < d) (hd' : d < 1) (x : Fin 3) :
    boundaryPotential d 0 x ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases x <;> norm_num [boundaryPotential, hd.le, hd'.le]

/-- Even the exact values give different target rows if row normalization
replaces the committor's holding convention at the stopping boundary. -/
theorem star_target_holding_disagrees (d : ℝ) (hd : 0 < d) (hd' : d < 1)
    [Fintype {x : Fin 3 // 0 < boundaryPotential d 0 x}] :
    let C := star d hd hd'
    let h := boundaryPotential d 0
    let x : {x : Fin 3 // 0 < h x} := ⟨1, by norm_num [h, boundaryPotential]⟩
    let y : {x : Fin 3 // 0 < h x} := ⟨0, by simpa [h, boundaryPotential] using hd⟩
    let D := C.committorDoob {1} {2} h ⟨1, rfl⟩ (star_equilibrium d hd hd') (boundaryPotential_unit d hd hd')
    D.kernel x y = d ∧ C.kernel 1 0 * h 0 / C.twistAverage h 1 = 1 := by
  dsimp only
  constructor
  · have hne : (⟨1, by norm_num [boundaryPotential]⟩ : {x : Fin 3 // 0 < boundaryPotential d 0 x}) ≠
        ⟨0, by simpa [boundaryPotential] using hd⟩ := fun eq => by
      exact (by decide : (1 : Fin 3) ≠ 0) (congrArg Subtype.val eq)
    unfold committorDoob
    rw [doobOn_kernel_ne _ _ _ _ _ _ _ hne]
    norm_num [boundaryPotential, starRow, star_kernel]
  · norm_num [twistAverage, boundaryPotential, starRow, star_kernel, Fin.sum_univ_three, hd.ne']

private def starClass (x : Fin 3) : Bool := decide (x = 1)

private theorem starClass_surjective : Function.Surjective starClass := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private noncomputable def classValue (b : Bool) : ℝ := if b then 2 else 1

private theorem classValue_pos (b : Bool) : 0 < classValue b := by cases b <;> norm_num [classValue]

/-- From two equivalent representatives the same twisted class transition
can have probabilities two thirds and zero, with unequal normalizers. -/
theorem exists_twist_representative_defect :
    ∃ (C : ReversibleChain (Fin 3)) (q : Fin 3 → Bool) (_ : Function.Surjective q)
      (H : Bool → ℝ) (hp : ∀ b, 0 < H b),
      q 0 = q 2 ∧ C.twistAverage (H ∘ q) 0 ≠ C.twistAverage (H ∘ q) 2 ∧
      sumFiber q ((C.twist (H ∘ q) (fun x => hp (q x))).kernel 0) true = 2 / 3 ∧
      sumFiber q ((C.twist (H ∘ q) (fun x => hp (q x))).kernel 2) true = 0 := by
  let C := star (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, starClass, starClass_surjective, classValue, classValue_pos, rfl, ?_, ?_, ?_⟩
  · norm_num [C, ReversibleChain.twistAverage, Function.comp_apply, classValue, starClass,
      star_kernel, starRow, Fin.sum_univ_three]
  all_goals
    rw [C.sumFiber_twist_kernel]
    norm_num [C, sumFiber, Finset.sum_filter, ReversibleChain.twistAverage, Function.comp_apply,
      classValue, starClass, star_kernel, starRow, Fin.sum_univ_three]

end Hstar.TwistExample
