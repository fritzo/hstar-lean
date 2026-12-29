module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Analytic sets by infinite paths through open graphs

Approximate a preimage by longer and longer compatible prefixes from a
countable dense family. Each edge checks a finite prefix of the output.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open MeasureTheory PiNat TopologicalSpace
variable {α : Type} [TopologicalSpace α] [DiscreteTopology α]

private theorem graph_range {F : (ℕ → ℕ) → (ℕ → α)} (hF : Continuous F) :
    ∃ E : ℕ → ℕ → Set (ℕ → α), (∀ i j, IsOpen (E i j)) ∧
      ∀ s, s ∈ Set.range F ↔ ∃ p : ℕ → ℕ, ∀ n, s ∈ E (p n) (p (n+1)) := by
  obtain ⟨u,hu⟩ := exists_dense_seq (ℕ → ℕ)
  let d := fun i : ℕ => i.unpair.1
  let v := fun i : ℕ => u i.unpair.2
  let E := fun i j => {s | d i < d j ∧ v j ∈ cylinder (v i) (d i) ∧
    s ∈ cylinder (F (v j)) (d j)}
  refine ⟨E, ?_, fun s => ?_⟩
  · intro i j
    by_cases h : d i < d j ∧ v j ∈ cylinder (v i) (d i)
    · simpa only [E, h.1, h.2, true_and, Set.ofPred_mem_eq] using
        (isOpen_cylinder _ (F (v j)) (d j))
    have e : E i j = ∅ := Set.eq_empty_of_forall_notMem fun _ he => h ⟨he.1,he.2.1⟩
    rw [e]
    exact isOpen_empty
  constructor
  · rintro ⟨t,rfl⟩
    have pick (n : ℕ) :
        ∃ j, d j = n ∧ v j ∈ cylinder t n ∧ F (v j) ∈ cylinder (F t) n := by
      obtain ⟨k,hk⟩ := hu.exists_mem_open
        ((isOpen_cylinder _ t n).inter ((isOpen_cylinder _ (F t) n).preimage hF))
        ⟨t,self_mem_cylinder _ _,self_mem_cylinder _ _⟩
      refine ⟨Nat.pair n k, ?_⟩
      simp only [d, v, Nat.unpair_pair, true_and]
      exact hk
    choose p hp using pick
    refine ⟨p, fun n => ?_⟩
    simp only [E, Set.mem_ofPred_eq, (hp n).1, (hp (n+1)).1]
    refine ⟨Nat.lt_succ_self _, mem_cylinder_iff.mpr fun i hi => ?_,
      (mem_cylinder_comm _ _ _).mpr (hp (n+1)).2.2⟩
    exact (mem_cylinder_iff.mp (hp (n+1)).2.1 i (by omega)).trans
      (mem_cylinder_iff.mp (hp n).2.1 i hi).symm
  rintro ⟨p,hp⟩
  have grows : StrictMono (fun n => d (p n)) := strictMono_nat_of_lt_succ fun n => (hp n).1
  have same {n m : ℕ} (h : n ≤ m) : v (p m) ∈ cylinder (v (p n)) (d (p n)) := by
    induction h with
    | refl => exact self_mem_cylinder _ _
    | @step m h ih =>
      apply mem_cylinder_iff.mpr
      intro i hi
      exact (mem_cylinder_iff.mp (hp m).2.1 i (hi.trans_le (grows.monotone h))).trans
        (mem_cylinder_iff.mp ih i hi)
  let t := fun i => v (p (i+1)) i
  have approx (n : ℕ) : v (p n) ∈ cylinder t n := by
    apply mem_cylinder_iff.mpr
    intro i hi
    exact mem_cylinder_iff.mp (same (show i+1 ≤ n from hi)) i
      ((Nat.lt_succ_self i).trans_le (grows.id_le _))
  refine ⟨t, funext fun i => ?_⟩
  have o := (isOpen_cylinder _ (F t) (i+1)).preimage hF
  obtain ⟨_,⟨w,n,rfl⟩,hw,sub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show t ∈ F ⁻¹' cylinder (F t) (i+1) from self_mem_cylinder _ _) o
  let k := max i n
  have mem : v (p (k+1)) ∈ cylinder w n := by
    apply mem_cylinder_iff.mpr
    intro j hj
    exact (mem_cylinder_iff.mp (approx (k+1)) j (by unfold k; omega)).trans
      (mem_cylinder_iff.mp hw j hj)
  have hi : i < d (p (k+1)) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (grows.id_le _)
  exact (mem_cylinder_iff.mp (show F (v (p (k+1))) ∈ cylinder (F t) (i+1) from sub mem)
    i (Nat.lt_succ_self i)).symm.trans (mem_cylinder_iff.mp (hp k).2.2 i hi).symm

theorem analytic_paths {P : Set (ℕ → α)} (h : AnalyticSet P) :
    ∃ E : ℕ → ℕ → Set (ℕ → α), (∀ i j, IsOpen (E i j)) ∧
      ∀ s, s ∈ P ↔ ∃ p : ℕ → ℕ, ∀ n, s ∈ E (p n) (p (n+1)) := by
  rw [AnalyticSet] at h
  rcases h with rfl | ⟨F,hF,rfl⟩
  · exact ⟨fun _ _ => ∅, fun _ _ => isOpen_empty, fun _ =>
      ⟨fun h => h.elim, fun ⟨_,hp⟩ => hp 0⟩⟩
  exact graph_range hF

end Hstar.Observation.Completion.StreamOrder
