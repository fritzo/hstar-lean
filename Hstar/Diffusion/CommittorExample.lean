module

public import Hstar.ForMathlib.MarkovDecomposition
public import Hstar.ForMathlib.MarkovResistance
import Hstar.ForMathlib.MarkovDoob

/-!
# A committor that varies inside a fiber

The two-class hitting example has no interior class when both classes are
boundary classes. Extend the Boolean-closure path by adding a source at
its first endpoint. The two original states in the merged class now have
different committor values, giving an exact capacity defect.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.CommittorExample

open ReversibleChain

/-- Any two-class committor with both classes as boundary classes is
determined pointwise by the boundary values. -/
theorem two_class_committor_eq_pullback {α : Type*} [Fintype α] (C : ReversibleChain α)
    (q : α → Bool) (hq : Function.Surjective q) {h : α → ℝ} {H : Bool → ℝ}
    (hh : C.IsEquilibrium (q ⁻¹' {true}) (q ⁻¹' {false}) h)
    (hH : (C.quotient q hq).IsEquilibrium {true} {false} H) : h = H ∘ q := by
  funext x
  cases eq : q x
  · exact (hh.1.2 x eq).trans (hH.1.2 (q x) eq).symm
  · exact (hh.1.1 x eq).trans (hH.1.1 (q x) eq).symm

/-- Merge the first two states and retain the two boundary states. -/
def classOf (x : Fin 4) : Fin 3 := if x = 2 then 1 else if x = 3 then 2 else 0

theorem classOf_surjective : Function.Surjective classOf := by
  intro a
  fin_cases a
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

noncomputable def edgeFlow (x y : Fin 4) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / 32 else
    if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) then 1 / 8 else 0

/-- Uniform mass on the path from state three via zero and one to state two.
The original Boolean-closure path keeps its transition probabilities. -/
noncomputable def raw : ReversibleChain (Fin 4) :=
  fillDiagonal (fun _ => 1 / 4) edgeFlow
    (by intro; norm_num) (by norm_num [Fin.sum_univ_four])
    (by intro x y; unfold edgeFlow; split_ifs <;> norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [edgeFlow])
    (by intro x; fin_cases x <;> norm_num [edgeFlow, Fin.sum_univ_four])

noncomputable def projected : ReversibleChain (Fin 3) := raw.quotient classOf classOf_surjective

/-- Raw committor, with value one at state three and zero at state two. -/
noncomputable def rawCommittor (x : Fin 4) : ℝ :=
  if x = 0 then 5 / 6 else if x = 1 then 1 / 6 else if x = 2 then 0 else 1

/-- The merged class has committor one half in the quotient chain. -/
noncomputable def classCommittor (x : Fin 3) : ℝ := if x = 0 then 1 / 2 else if x = 1 then 0 else 1

theorem rawCommittor_equilibrium :
    raw.IsEquilibrium (classOf ⁻¹' {2}) (classOf ⁻¹' {1}) rawCommittor := by
  constructor
  · constructor
    · intro x hx
      change classOf x = 2 at hx
      fin_cases x <;> norm_num [classOf] at hx
      norm_num [rawCommittor]
    · intro x hx
      change classOf x = 1 at hx
      fin_cases x <;> norm_num [classOf] at hx
      norm_num [rawCommittor]
  · intro x hx
    fin_cases x <;>
      norm_num [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, classOf] at hx
    all_goals norm_num [rawCommittor, kernel, raw, fillDiagonal, edgeFlow, Fin.sum_univ_four]

theorem classCommittor_equilibrium : projected.IsEquilibrium {2} {1} classCommittor := by
  classical
  constructor
  · constructor
    · intro x hx
      change x = 2 at hx
      subst x
      norm_num [classCommittor]
    · intro x hx
      change x = 1 at hx
      subst x
      norm_num [classCommittor]
  · intro x hx
    fin_cases x <;> norm_num [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff] at hx
    have probability := raw.mass_mul_quotient_kernel_sum classOf classOf_surjective 0 classCommittor
    change projected.mass 0 * (∑ d, projected.kernel 0 d * classCommittor d) = _ at probability
    have mass : projected.mass 0 = 1 / 2 := by
      change sumFiber classOf (fun _ => (1 / 4 : ℝ)) 0 = _
      rw [sumFiber, Finset.sum_filter, Fin.sum_univ_four]
      norm_num [classOf]
    have weighted :
        sumFiber classOf (fun x => raw.mass x * ∑ y, raw.kernel x y * classCommittor (classOf y)) 0 = 1 / 4 := by
      rw [sumFiber, Finset.sum_filter, Fin.sum_univ_four]
      norm_num [classOf, classCommittor, kernel, raw, fillDiagonal, edgeFlow, Fin.sum_univ_four]
    rw [mass, weighted] at probability
    change classCommittor 0 = ∑ d, projected.kernel 0 d * classCommittor d
    rw [show classCommittor 0 = 1 / 2 by norm_num [classCommittor]]
    linarith only [probability]

theorem rawCommittor_ne_pullback : rawCommittor ≠ classCommittor ∘ classOf := by
  intro eq
  have val := congrFun eq (0 : Fin 4)
  norm_num [rawCommittor, classCommittor, classOf] at val

/-- The two capacities differ by one twenty-fourth, with one seventy-second
of defect energy carried by the edge inside the merged class. -/
theorem committor_defect :
    projected.capacity {2} {1} - raw.capacity (classOf ⁻¹' {2}) (classOf ⁻¹' {1}) = 1 / 24 ∧
      raw.withinDirichlet classOf classOf_surjective (rawCommittor - classCommittor ∘ classOf) = 1 / 72 := by
  classical
  constructor
  · unfold projected
    rw [raw.capacity_quotient_sub_eq_dirichlet classOf classOf_surjective
      rawCommittor_equilibrium classCommittor_equilibrium]
    norm_num [dirichlet, rawCommittor, classCommittor, classOf, raw, edgeFlow, fillDiagonal,
      Pi.sub_apply, Function.comp_apply, Fin.sum_univ_four]
  · rw [raw.withinDirichlet_eq_sum classOf classOf_surjective]
    simp only [Fin.sum_univ_four, sumFiber, Finset.sum_filter]
    norm_num [rawCommittor, classCommittor, classOf, raw, edgeFlow, fillDiagonal,
      Pi.sub_apply, Function.comp_apply, Fin.sum_univ_four]

end Hstar.Diffusion.CommittorExample
