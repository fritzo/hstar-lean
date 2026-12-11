module

public import Hstar.Diffusion.ClosureQuotient
public import Hstar.Markov.Search

/-!
# A typed quotient can slow a point-to-point search

The Boolean cast merges the closed start with two representatives of join.
The first join representative carries the fast path; the second carries
stationary mass but contributes little flow to the closed target.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Observation.Behavior.ClosureTrap

open ReversibleChain

/-- The start is the greatest behavior, the target is the least behavior,
and the other inputs are distinct closed terms representing join. -/
def readTerm (x : Fin 4) : Term :=
  if x = 0 then .top else if x = 1 then .j else if x = 2 then .bottom else
    .app (.app .k .j) .k

noncomputable def read (x : Fin 4) : Behavior := Algebra.denote (readTerm x)

private theorem read_three : read 3 = Algebra.denote .j := by
  change app (app (Algebra.denote .k) (Algebra.denote .j)) (Algebra.denote .k) = _
  rw [k_apply]

/-- The true label is the singleton target fiber. -/
def classOf (x : Fin 4) : Bool := decide (x = 2)

private theorem classOf_surjective : Function.Surjective classOf := by
  intro b
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

private theorem cast_read (x : Fin 4) :
    app boolCast (read x) = if classOf x then ⊥ else Top.top := by
  fin_cases x
  · simpa [read, readTerm, classOf, denote_top] using boolCast_top
  · exact boolCast_join
  · simpa [read, readTerm, classOf, denote_bottom] using boolCast_bot
  · change app boolCast (read 3) = Top.top
    rw [read_three, boolCast_join]

theorem cast_fibers (x y : Fin 4) :
    app boolCast (read x) = app boolCast (read y) ↔ classOf x = classOf y := by
  rw [cast_read, cast_read]
  cases classOf x <;> cases classOf y <;> simp [Ne.symm bot_ne_top]

/-- Symmetric flow on the three edges into the target and the fast first
edge from the start to join. -/
noncomputable def rawFlow (x y : Fin 4) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1 / 8 else
  if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 / 16 else
  if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1 / 128 else
  if (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3) then 1 / 256 else 0

noncomputable def raw : ReversibleChain (Fin 4) :=
  fillDiagonal (fun _ => 1 / 4) rawFlow (by intro; norm_num) (by norm_num [Fin.sum_univ_four])
    (by intro x y; unfold rawFlow; split_ifs <;> norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [rawFlow])
    (by intro x; fin_cases x <;> norm_num [rawFlow, Fin.sum_univ_four])

/-- The Boolean labels are in bijection with the represented closure image. -/
noncomputable def projected : ReversibleChain Bool := raw.quotient classOf (by exact classOf_surjective)

/-- The represented image of the Boolean closure in this example. -/
abbrev Image := Set.range (fun x : Fin 4 => app boolCast (read x))

noncomputable instance : Fintype Image := Fintype.ofFinite _

/-- Label the bottom class true and the other class false. -/
noncomputable def imageClass (y : Image) : Bool := open scoped Classical in
  decide (y.val = (⊥ : Behavior))

private theorem imageClass_labels (x : Fin 4) : imageClass (closureImageMap boolCast read x) = classOf x := by
  classical
  unfold imageClass
  change decide (app boolCast (read x) = (⊥ : Behavior)) = classOf x
  rw [cast_read]
  cases classOf x <;> simp [Ne.symm bot_ne_top]

theorem imageClass_bijective : Function.Bijective imageClass := by
  have onto := closureImageMap_surjective boolCast read
  constructor
  · intro a b eq
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    rw [imageClass_labels, imageClass_labels] at eq
    exact Subtype.ext ((cast_fibers x y).mpr eq)
  · intro b
    obtain ⟨x, rfl⟩ := classOf_surjective b
    exact ⟨closureImageMap boolCast read x, imageClass_labels x⟩

/-- The two-state chain is exactly the definable closure quotient with
its image relabeled by a bijection. -/
theorem projected_eq_closureQuotient :
    (closureQuotient raw boolCast read).quotient imageClass imageClass_bijective.surjective =
      projected := by
  rw [closureQuotient, raw.quotient_comp]
  have eq : imageClass ∘ closureImageMap boolCast read = classOf := funext imageClass_labels
  simp [eq, projected]

private theorem projected_mass (b : Bool) : projected.mass b = if b then 1 / 4 else 3 / 4 := by
  classical
  change sumFiber classOf (fun _ => (1 / 4 : ℝ)) b = _
  rw [sumFiber, Finset.sum_filter, Fin.sum_univ_four]
  cases b <;> norm_num [classOf]

private theorem projected_flow (x y : Bool) (h : x ≠ y) : projected.flow x y = 19 / 256 := by
  classical
  cases x <;> cases y <;> simp_all [projected, quotient, sumFiber, Finset.sum_filter,
    Fin.sum_univ_four, raw, fillDiagonal, rawFlow, classOf] <;> norm_num

private theorem gap_lt : raw.spectralGap < projected.spectralGap := by
  let f (x : Fin 4) : ℝ := if x = 3 then 1 else 0
  have var : raw.variance f = 3 / 16 := by
    norm_num [variance, mean, f, raw, fillDiagonal, Fin.sum_univ_four]
  have energy : raw.dirichlet f f = 1 / 256 := by
    norm_num [dirichlet, f, raw, fillDiagonal, rawFlow, Fin.sum_univ_four]
  have upper : raw.spectralGap ≤ ((1 / 48 : ℝ) : EReal) := by
    have h := iInf_le (fun g : {g : Fin 4 → ℝ // 0 < raw.variance g} =>
      ((raw.dirichlet g.val g.val / raw.variance g.val : ℝ) : EReal))
      ⟨f, by rw [var]; norm_num⟩
    norm_num [energy, var] at h
    exact h
  have lower : ((19 / 48 : ℝ) : EReal) ≤ projected.spectralGap := by
    apply projected.le_spectralGap_of_flow_lower_bound
    intro x y h
    rw [projected_flow x y h, projected_mass, projected_mass]
    cases x <;> cases y <;> simp_all <;> norm_num
  exact upper.trans_lt ((EReal.coe_lt_coe_iff.mpr (by norm_num)).trans_le lower)

private noncomputable def rawHitting (x : Fin 4) : ℝ :=
  if x = 0 then 160 / 19 else if x = 1 then 132 / 19 else if x = 2 then 0 else 64

private theorem rawHitting_solution : raw.IsHittingSolution ({2} : Set (Fin 4)) rawHitting := by
  constructor
  · intro x hx
    have eq : x = 2 := hx
    simp [eq, rawHitting]
  · intro x hx
    fin_cases x <;> norm_num at hx
    all_goals norm_num [rawHitting, kernel, raw, fillDiagonal, rawFlow, Fin.sum_univ_four]

private theorem raw_hit : raw.hittingTime {2} 0 = 160 / 19 := by
  have entry : ∀ x ∉ ({2} : Finset (Fin 4)), 1 / 64 ≤ ∑ y ∈ ({2} : Finset (Fin 4)), raw.kernel x y := by
    intro x hx
    fin_cases x <;> norm_num at hx
    all_goals norm_num [kernel, raw, fillDiagonal, rawFlow]
  have solves : raw.IsHittingSolution (↑({2} : Finset (Fin 4))) rawHitting := by simpa using rawHitting_solution
  have eq := raw.hittingSolution_unique {2} entry (by norm_num) solves
    (raw.hittingTime_isHittingSolution {2} entry (by norm_num) (by norm_num))
  simpa [rawHitting] using (congrFun eq 0).symm

private theorem projected_hit : projected.hittingTime {true} false = 192 / 19 := by
  have entryEq : projected.kernel false true = 19 / 192 := by
    rw [kernel, projected_flow false true (by decide), projected_mass]
    norm_num
  have entry : ∀ b ∉ ({true} : Finset Bool), 19 / 192 ≤ ∑ y ∈ ({true} : Finset Bool), projected.kernel b y := by
    intro b hb
    cases b <;> simp_all
  let h : Bool → ℝ := fun b => if b then 0 else 192 / 19
  have solves : projected.IsHittingSolution ({true} : Set Bool) h := by
    have sum := projected.kernel_sum false
    simp only [Fintype.sum_bool, entryEq] at sum
    have diag : projected.kernel false false = 1 - 19 / 192 := by linarith
    constructor
    · intro x hx
      have eq : x = true := hx
      simp [eq, h]
    · intro x hx
      cases x
      · norm_num [h, diag, Fintype.sum_bool]
      · simp at hx
  have solves' : projected.IsHittingSolution (↑({true} : Finset Bool)) h := by simpa using solves
  have eq := projected.hittingSolution_unique {true} entry (by norm_num) solves'
    (projected.hittingTime_isHittingSolution {true} entry (by norm_num) (by norm_num))
  simpa [h] using (congrFun eq false).symm

/-- The Boolean cast is a definable closure, fixes both endpoints, strictly
increases the gap, and strictly increases the mean first-hit time from the
specified start. The fast route uses the nonfixed join representative. -/
theorem strict_gap_and_slower_hit :
    TypeConstruction.IsClosure boolCast ∧
    app boolCast (read 0) = read 0 ∧ app boolCast (read 2) = read 2 ∧
    app boolCast (read 1) ≠ read 1 ∧
    raw.spectralGap < projected.spectralGap ∧
    raw.kernel 0 1 = 1 / 2 ∧ raw.kernel 1 2 = 1 / 4 ∧
    raw.hittingTime {2} 0 = 160 / 19 ∧
    projected.hittingTime {true} false = 192 / 19 ∧
    raw.hittingTime {2} 0 < projected.hittingTime {true} false := by
  refine ⟨closure_boolCast, ?_, ?_, ?_, gap_lt, ?_, ?_, raw_hit, projected_hit, ?_⟩
  · simpa [read, readTerm, denote_top] using boolCast_top
  · simpa [read, readTerm, denote_bottom] using boolCast_bot
  · intro h
    have heq : (Top.top : Behavior) = Algebra.denote .j := boolCast_join.symm.trans h
    have test := congrArg (fun x => app (app x ⊥) ⊥) heq
    rw [top_apply, top_apply, j_apply, sup_idem] at test
    exact top_ne_bot test
  · norm_num [kernel, raw, fillDiagonal, rawFlow]
  · norm_num [kernel, raw, fillDiagonal, rawFlow]
  · rw [raw_hit, projected_hit]
    norm_num

end Hstar.Observation.Behavior.ClosureTrap
