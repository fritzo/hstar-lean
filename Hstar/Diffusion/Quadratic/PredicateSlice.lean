module

public import Hstar.Diffusion.Quadratic.PredicateLimit

/-!
# Backward demand for a fixed number of predicate rounds

-/

@[expose] public section
namespace Hstar.Diffusion.Quadratic

variable {A B X E I : Type}

namespace Gate

variable [DecidableEq I]

def inputs : Gate I → Finset I
  | .miss | .all => ∅
  | .left i | .right i => {i}
  | .both i j | .either i j => {i,j}
  | .disjoint s t | .best s t => s.inputs ∪ t.inputs

theorem eval_congr {v w : I → ℝ} (g : Gate I) (h : ∀ i ∈ g.inputs, v i = w i) :
    eval v g = eval w g := by
  induction g with
  | miss | all => rfl
  | left i | right i => exact h i (by simp [inputs])
  | both i j | either i j =>
    rw [eval, eval, h i (by simp [inputs]), h j (by simp [inputs])]
  | best s t hs ht | disjoint s t hs ht =>
    simp only [inputs] at h
    rw [eval, eval, hs (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht (fun i hi => h i (Finset.mem_union_right _ hi))]

end Gate

namespace PredicateTable

variable [DecidableEq I] [Fintype B] {M : Algebra A B X} (T : PredicateTable M I)

/-- One layer includes the old cell itself because the update retains its maximum. -/
def previous (rules : I → B → Gate I) (s : Finset I) : Finset I :=
  s ∪ s.biUnion fun i => Finset.univ.biUnion fun b => (rules i b).inputs

/-- Generate rule cells only for indices reached from the requested outputs. -/
def demand (rules : I → B → Gate I) (s : Finset I) : ℕ → Finset I
  | 0 => s
  | k+1 => demand rules (previous rules s) k

theorem demand_subset (rules : I → B → Gate I) (s : Finset I) (k : ℕ) :
    s ⊆ demand rules s k := by
  induction k generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact Finset.Subset.trans Finset.subset_union_left (ih (previous rules s))

/-- Agreement on the backward slice suffices at every choice of grammar weights. -/
theorem iter_congr (U : PredicateTable M I) (G : Grammar A B) (v w : I → ℝ)
    (k : ℕ) (s : Finset I)
    (h : ∀ i ∈ demand T.rule s k, v i = w i ∧ T.gen i = U.gen i ∧ T.rule i = U.rule i) :
    ∀ i ∈ s, T.iter G v k i = U.iter G w k i := by
  induction k generalizing s with
  | zero => exact fun i hi => (h i hi).1
  | succ k ih =>
    intro i hi
    have prev := ih (previous T.rule s) h
    have hprev : i ∈ previous T.rule s := Finset.mem_union_left _ hi
    obtain ⟨_, hg, hr⟩ := h i (demand_subset T.rule s (k+1) hi)
    simp only [iter, prev _ hprev]
    congr 1
    unfold update
    rw [hg, ← hr]
    have he (b : B) : Gate.eval (T.iter G v k) (T.rule i b) =
        Gate.eval (U.iter G w k) (T.rule i b) :=
      Gate.eval_congr _ fun j hj => prev j (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hj⟩⟩))
    simp only [he]

def prune (keep : Finset I) : PredicateTable M I where
  event := T.event
  gen i a := if i ∈ keep then T.gen i a else false
  rule i b := if i ∈ keep then T.rule i b else .miss
  gen_sound i a h := by split at h <;> first | contradiction | exact T.gen_sound i a h
  valid i b := by split <;> first | exact T.valid i b | trivial
  sound i b x y h := by split at h <;> first | exact T.sound i b x y h | contradiction

theorem prune_rate (G : Grammar A B) (v : I → ℝ) (k : ℕ) (l r : B → I) :
    let roots := Finset.univ.image l ∪ Finset.univ.image r
    let U := T.prune (demand T.rule roots k)
    rate G l r (U.iter G v k) = rate G l r (T.iter G v k) := by
  intro roots U
  have he := T.iter_congr U G v v k roots (by
    intro i hi
    exact ⟨rfl, funext fun _ => by simp [U, prune, hi], funext fun _ => by simp [U, prune, hi]⟩)
  have hl (b : B) := he (l b) (Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ b)))
  have hr (b : B) := he (r b) (Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ b)))
  simp only [rate, hl, hr]

end PredicateTable

end Hstar.Diffusion.Quadratic
