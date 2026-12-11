module

public import Hstar.Diffusion.BehavioralMetric
public import Hstar.ForMathlib.MarkovCompression
public import Hstar.ForMathlib.MarkovHittingBudget
import Hstar.Diffusion.BehavioralDepth
import Hstar.Diffusion.BehavioralSearch
import Hstar.Pair.JoinObstruction
import Hstar.ZeroCompositeDensity
import Mathlib.Algebra.BigOperators.Field

/-!
# A leaf-edit barrier removed by sound compression

The source programs all compute the constant combinator. Their discarded
argument contains a run of join symbols. Reaching the large target requires
crossing the slice with a full run, whose prior relative to the start is
exponentially small. Both classes also have a compact representative.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.CompressionExample

/-- The first i of n editable symbols are join symbols, and the rest are
constant symbols. The last leaf is a fixed constant symbol. -/
def payload : ℕ → ℕ → Term
  | 0, _ => .k
  | n + 1, 0 => .app .k (payload n 0)
  | n + 1, i + 1 => .app .j (payload n i)

theorem payload_size (n i : ℕ) : (payload n i).appCount = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [payload, Term.appCount, ih]

theorem payload_edit (n : ℕ) {i : ℕ} (hi : i < n) : (payload n i).SingleLeafEdit (payload n (i + 1)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact (LeafEdit.leaf ⟨trivial, trivial, (by decide : Term.k ≠ Term.j)⟩).left (payload n 0)
    | succ i => exact (ih (i := i) (by omega)).right .j

/-- A large source representative. The argument is erased by the constant
combinator at the head. -/
def pending (n i : ℕ) : Term := .app (.app .k .k) (payload n i)

/-- The large target is reached by changing the retained constant symbol
to the substitution symbol after the discarded payload is fully marked. -/
def largeTarget (n : ℕ) : Term := .app (.app .k .s) (payload n n)

/-- In the full syntax space the retained symbol can also be edited before
marking the discarded payload. This transition is absent from the selected
finite space for positive padding lengths. -/
def shortcut (n : ℕ) : Term := .app (.app .k .s) (payload n 0)

theorem pending_size (n i : ℕ) : (pending n i).appCount = n + 2 := by
  simp only [pending, Term.appCount, payload_size]; omega

theorem largeTarget_size (n : ℕ) : (largeTarget n).appCount = n + 2 := by
  simp only [largeTarget, Term.appCount, payload_size]; omega

theorem pending_denote (n i : ℕ) :
    (Algebra.denote (pending n i) : Observation.Behavior) = Algebra.denote .k :=
  Algebra.step_sound (.k _ _)

theorem largeTarget_denote (n : ℕ) :
    (Algebra.denote (largeTarget n) : Observation.Behavior) = Algebra.denote .s :=
  Algebra.step_sound (.k _ _)

theorem pending_edit (n : ℕ) {i : ℕ} (hi : i < n) :
    (pending n i).SingleLeafEdit (pending n (i + 1)) := (payload_edit n hi).right _

theorem last_edit (n : ℕ) : (pending n n).SingleLeafEdit (largeTarget n) :=
  ((LeafEdit.leaf ⟨trivial, trivial, (by decide : Term.k ≠ Term.s)⟩).right Term.k).left _

theorem shortcut_edit (n : ℕ) : (pending n 0).SingleLeafEdit (shortcut n) :=
  ((LeafEdit.leaf ⟨trivial, trivial, (by decide : Term.k ≠ Term.s)⟩).right Term.k).left _

theorem shortcut_denote (n : ℕ) :
    (Algebra.denote (shortcut n) : Observation.Behavior) = Algebra.denote .s :=
  Algebra.step_sound (.k _ _)

def targets (n : ℕ) : Finset Term := {.s, largeTarget n}

def terms (n : ℕ) : Finset Term := insert .k ((Finset.range (n + 1)).image (pending n)) ∪ targets n

theorem shortcut_not_mem (n : ℕ) (positive : 0 < n) : shortcut n ∉ terms n := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_insert.mp h with h | h
    · simp [shortcut] at h
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp h
      simp [pending, shortcut] at eq
  · rcases Finset.mem_insert.mp h with h | h
    · simp [shortcut] at h
    · have eq := Finset.mem_singleton.mp h
      cases n with
      | zero => exact (Nat.not_lt_zero _ positive).elim
      | succ n => simp [shortcut, largeTarget, payload] at eq

abbrev State (n : ℕ) := {t // t ∈ terms n}

def read (n : ℕ) : State n ↪ Term := ⟨Subtype.val, Subtype.val_injective⟩

def compactStart (n : ℕ) : State n := ⟨.k, by simp [terms]⟩
def compactGoal (n : ℕ) : State n := ⟨.s, by simp [terms, targets]⟩
def largeStart (n : ℕ) : State n := ⟨pending n 0, by
  exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩))⟩
def largeGoal (n : ℕ) : State n := ⟨largeTarget n, by simp [terms, targets]⟩

/-- The sequence of large states witnesses connectivity of the unaugmented
walk from its large start to its large target. -/
def trail (n i : ℕ) : State n :=
  if hi : i < n + 1 then
    ⟨pending n i, Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))⟩
  else largeGoal n

theorem trail_edit (n i : ℕ) (hi : i ≤ n) :
    (read n (trail n i)).SingleLeafEdit (read n (trail n (i + 1))) := by
  by_cases before : i < n
  · simp only [trail, dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_left (Nat.succ_lt_succ before)]
    exact pending_edit n before
  · have eq : i = n := by omega
    subst i
    simp only [trail, dite_eq_left (Nat.lt_succ_self n), dite_eq_right (lt_irrefl _)]
    exact last_edit n

instance (n : ℕ) : Nonempty (State n) := ⟨compactStart n⟩

def goal (n : ℕ) : Finset (State n) := Finset.univ.filter fun x => read n x ∈ targets n

def classOf (n : ℕ) (x : State n) : Bool := decide (x ∈ goal n)

theorem compactStart_not_mem (n : ℕ) : compactStart n ∉ goal n := by
  simp [compactStart, read, goal, targets, largeTarget]

theorem compactGoal_mem (n : ℕ) : compactGoal n ∈ goal n := by
  simp [compactGoal, read, goal, targets]

theorem largeGoal_mem (n : ℕ) : largeGoal n ∈ goal n := by
  simp [largeGoal, read, goal, targets]

theorem classOf_surjective (n : ℕ) : Function.Surjective (classOf n) := by
  intro b
  cases b
  · exact ⟨compactStart n, decide_eq_false (compactStart_not_mem n)⟩
  · exact ⟨compactGoal n, decide_eq_true (compactGoal_mem n)⟩

/-- Deterministic compression onto the two compact representatives. It
preserves the semantics of every state in the finite syntax space. -/
def compress (n : ℕ) (x : State n) : State n :=
  if x ∈ goal n then compactGoal n else compactStart n

theorem compress_sound (n : ℕ) (x : State n) :
    (Algebra.denote (read n (compress n x)) : Observation.Behavior) = Algebra.denote (read n x) := by
  by_cases hx : x ∈ goal n
  · simp only [compress, hx, ite_true]
    obtain hx | hx := Finset.mem_insert.mp (Finset.mem_filter.mp hx).2
    · rw [hx]
      rfl
    · rw [Finset.mem_singleton.mp hx, largeTarget_denote]
      rfl
  · simp only [compress, hx, ite_false]
    have member : read n x ∈ terms n := x.property
    rcases Finset.mem_union.mp member with ha | hb
    · rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        rfl
      · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp h
        rw [← eq, pending_denote]
        rfl
    · exact (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim

theorem classOf_sound (n : ℕ) {x y : State n} (h : classOf n x = classOf n y) :
    (Algebra.denote (read n x) : Observation.Behavior) = Algebra.denote (read n y) := by
  rw [← compress_sound n x, ← compress_sound n y]
  have same : x ∈ goal n ↔ y ∈ goal n := by
    exact decide_eq_decide.mp h
  simp only [compress, same]

/-- The target labels arise from one actual closed convergence probe.
It applies the candidate to identity, bottom, and identity in sequence.
The target behavior is the one with the negative label. -/
theorem exists_target_probe (n : ℕ) : ∃ c : Term, ∀ x : State n,
    Observation.Behavior.lhsAccepts c (Algebra.denote (read n x)) ↔ x ∉ goal n := by
  let i : Observation.Behavior := Algebra.denote .identity
  let stack : List Observation.Behavior := [i, ⊥, i]
  obtain ⟨c, hc⟩ := Observation.Behavior.exists_term (Observation.Behavior.stackMap stack)
  have constant :
      Observation.Behavior.applyList (Algebra.denote .k) stack = i := by
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .k) i) ⊥) i = i
    rw [Algebra.k_apply, show Algebra.app i i = i from Observation.Behavior.identity_apply i]
  have substitution :
      Observation.Behavior.applyList (Algebra.denote .s) stack = ⊥ := by
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) i) ⊥) i = ⊥
    rw [Algebra.s_apply, show Algebra.app i i = i from Observation.Behavior.identity_apply i,
      show Algebra.app (⊥ : Observation.Behavior) i = ⊥ from Observation.Behavior.bot_apply i,
      show Algebra.app i ⊥ = ⊥ from Observation.Behavior.identity_apply ⊥]
  refine ⟨c, fun x => ?_⟩
  rw [← compress_sound n x, Observation.Behavior.lhsAccepts, hc, Observation.Behavior.stackMap_apply]
  by_cases hx : x ∈ goal n
  · rw [compress, ite_eq_left hx]
    change Observation.Behavior.applyList (Algebra.denote .s) stack ≠ ⊥ ↔ _
    simp [substitution, hx]
  · rw [compress, ite_eq_right hx]
    change Observation.Behavior.applyList (Algebra.denote .k) stack ≠ ⊥ ↔ _
    rw [constant]
    exact ⟨fun _ => hx, fun _ => Observation.Behavior.identity_ne_bot⟩

/-- Balanced weights for the two compact symbols and a factor of one half
per marked leaf. -/
noncomputable def grammar : GrammarWeights :=
  ⟨1, 1, 1 / 2, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The same source in the full syntax walk has a single-edit route to the
target class with inverse-linear probability. The exponential separation
uses the available syntax in the truncated walk. -/
theorem infinite_shortcut_probability (n : ℕ) :
    grammar.infiniteLeafFlow (pending n 0) (shortcut n) / grammar.infiniteMass (pending n 0) =
      (2 * ((n : ℝ) + 3))⁻¹ := by
  have critical : 4 * grammar.app * grammar.leafWeight ≤ 1 := by
    norm_num [grammar, GrammarWeights.leafWeight]
  have equal : grammar.infiniteMass (shortcut n) = grammar.infiniteMass (pending n 0) := rfl
  have prob : leafProposal id (pending n 0) (shortcut n) = (2 * ((n : ℝ) + 3))⁻¹ := by
    simp only [leafProposal, id_eq, ite_eq_left (Term.mem_leafNeighbors.mpr (shortcut_edit n)),
      Term.leafChoices, pending_size]
    push_cast
    ring
  rw [GrammarWeights.infiniteLeafFlow, equal, min_self, prob, mul_comm,
    mul_div_cancel_right₀ _ (grammar.infiniteMass_pos critical _).ne']

noncomputable def localWalk (n : ℕ) : ReversibleChain (State n) := grammar.leafWalk (read n)

noncomputable def oracleWalk (n : ℕ) : ReversibleChain (State n) :=
  (localWalk n).withRefresh (classOf n) (classOf_surjective n) (1 / 2) (by norm_num) (by norm_num)

private theorem weight_le_one (t : Term) : grammar.weight t ≤ 1 := by
  induction t with
  | s | k | j => norm_num [grammar, GrammarWeights.weight]
  | app f x hf hx =>
    change (1 / 16 : ℝ) * (grammar.weight f * grammar.weight x) ≤ 1
    exact (mul_le_of_le_one_right (by norm_num)
      ((mul_le_of_le_one_right (grammar.weight_pos f).le hx).trans hf)).trans (by norm_num)

theorem compress_weight_ge (n : ℕ) (x : State n) :
    grammar.weight (read n x) ≤ grammar.weight (read n (compress n x)) := by
  unfold compress
  split
  · exact weight_le_one _
  · exact weight_le_one _

private theorem payload_zero_weight (n : ℕ) : grammar.weight (payload n 0) = (1 / 16 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [payload, GrammarWeights.weight, grammar]
  | succ n ih =>
    change (1 / 16 : ℝ) * (1 * grammar.weight (payload n 0)) = _
    rw [one_mul, ih, pow_succ, mul_comm]

private theorem payload_full_weight (n : ℕ) :
    grammar.weight (payload n n) = ((1 / 16 : ℝ) * (1 / 2)) ^ n := by
  induction n with
  | zero => norm_num [payload, GrammarWeights.weight, grammar]
  | succ n ih =>
    change (1 / 16 : ℝ) * ((1 / 2 : ℝ) * grammar.weight (payload n n)) = _
    rw [ih, pow_succ]
    ring

theorem start_weight (n : ℕ) :
    grammar.weight (read n (largeStart n)) = (1 / 16 : ℝ) ^ (n + 2) := by
  change grammar.weight (pending n 0) = _
  unfold pending
  simp only [GrammarWeights.weight, show grammar.app = 1 / 16 from rfl,
    show grammar.k = 1 from rfl, payload_zero_weight, pow_add]
  ring

theorem target_weight (n : ℕ) :
    grammar.weight (read n (largeGoal n)) = (1 / 16 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ n := by
  change grammar.weight (largeTarget n) = _
  unfold largeTarget
  simp only [GrammarWeights.weight, show grammar.app = 1 / 16 from rfl, show grammar.k = 1 from rfl,
    show grammar.s = 1 from rfl, payload_full_weight, mul_pow, pow_add]
  ring

private theorem local_invariant (n : ℕ) (x y : State n)
    (hx : (read n x).appCount = n + 2) (hy : (read n y).appCount ≠ n + 2) :
    (localWalk n).kernel x y = 0 := by
  have ne : x ≠ y := fun h => hy (h ▸ hx)
  have zero : leafProposal (read n) x y = 0 := by
    rw [leafProposal, ite_eq_right]
    intro h
    exact hy ((Term.appCount_eq_of_singleLeafEdit (Term.mem_leafNeighbors.mp h)).symm.trans hx)
  rw [ReversibleChain.kernel, localWalk, grammar.leafWalk_flow_ne _ ne, zero, mul_zero, zero_div]

private theorem agrees_on_large (n : ℕ) (x : State n) (hx : (read n x).appCount = n + 2) :
    x ∈ goal n ↔ x ∈ ({largeGoal n} : Finset (State n)) := by
  refine ⟨fun h => ?_, fun h => (Finset.mem_singleton.mp h).symm ▸ largeGoal_mem n⟩
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).2 with eq | eq
  · rw [eq] at hx
    simp only [Term.appCount] at hx
    omega
  · exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp eq))

/-- Every finite-horizon hitting probability in the unaugmented walk is
bounded by the time horizon times the exponentially small relative weight
of the only reachable target representative. -/
theorem local_hitBy_le (n t : ℕ) :
    (localWalk n).hitBy (goal n) t (largeStart n) ≤ (t + 1 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have same := (localWalk n).hitBy_eq_of_invariant (goal n) {largeGoal n}
    {x | (read n x).appCount = n + 2} (fun x hx y hy => local_invariant n x y hx hy)
    (agrees_on_large n) t (x := largeStart n) (pending_size n 0)
  rw [same]
  refine ((localWalk n).hitBy_le_of_stationary_mass {largeGoal n} t (largeStart n)).trans_eq ?_
  simp only [Finset.sum_singleton, localWalk, GrammarWeights.leafWalk_mass, GrammarWeights.mass,
    start_weight, target_weight]
  have partition := (grammar.partition_pos (read n)).ne'
  have pow : (1 / 16 : ℝ) ^ (n + 2) ≠ 0 := by positivity
  field_simp

private theorem partition_le (n : ℕ) : grammar.partition (read n) ≤ 5 := by
  have fits (x : State n) : (read n x).appCount ≤ n + 2 := by
    have member : read n x ∈ terms n := x.property
    rcases Finset.mem_union.mp member with hx | hx
    · rcases Finset.mem_insert.mp hx with he | he
      · simp [he, Term.appCount]
      · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp he
        rw [← eq, pending_size]
    · rcases Finset.mem_insert.mp hx with he | he
      · simp [he, Term.appCount]
      · rw [Finset.mem_singleton.mp he, largeTarget_size]
  have eq : grammar.partition (read n) = ∑ t ∈ terms n, grammar.weight t := by
    unfold GrammarWeights.partition
    symm
    exact Finset.sum_subtype (terms n) (fun _ => Iff.rfl) _
  rw [eq]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Term.depthTerms (n + 2))
    (fun t ht => Term.mem_depthTerms.mpr (t.depth_le_appCount.trans (fits ⟨t, ht⟩)))
    (fun y _ _ => (grammar.weight_pos y).le)).trans ?_
  exact (grammar.depthPartition_le (by norm_num [grammar, GrammarWeights.leafWeight]) _).trans_eq
    (by norm_num [grammar, GrammarWeights.leafWeight])

private theorem raw_compact_kernel (n : ℕ) :
    (localWalk n).kernel (compactStart n) (compactGoal n) = 1 / 2 := by
  have ne : compactStart n ≠ compactGoal n :=
    fun h => compactStart_not_mem n (h ▸ compactGoal_mem n)
  have edit : (read n (compactStart n)).SingleLeafEdit (read n (compactGoal n)) := by
    change Term.k.SingleLeafEdit Term.s
    exact .leaf ⟨trivial, trivial, by decide⟩
  have prop : leafProposal (read n) (compactStart n) (compactGoal n) = 1 / 2 := by
    rw [leafProposal, ite_eq_left (Term.mem_leafNeighbors.mpr edit)]
    norm_num [read, compactStart, Term.leafChoices, Term.appCount]
  rw [ReversibleChain.kernel, localWalk, grammar.leafWalk_flow_ne _ ne, prop,
    GrammarWeights.leafWalk_mass]
  have same : grammar.mass (read n) (compactStart n) = grammar.mass (read n) (compactGoal n) := rfl
  rw [← same, min_self, mul_comm, mul_div_cancel_right₀ _ (grammar.mass_pos (read n) _).ne']

private theorem oracle_hitBy_two (n : ℕ) (x : State n) : 1 / 40 ≤ (oracleWalk n).hitBy (goal n) 2 x := by
  by_cases hx : x ∈ goal n
  · rw [(oracleWalk n).hitBy_eq_one _ hx]
    norm_num
  have cls : classOf n x = classOf n (compactStart n) :=
    (decide_eq_false hx).trans (decide_eq_false (compactStart_not_mem n)).symm
  have mass : 1 / 5 ≤ (localWalk n).mass (compactStart n) := by
    change 1 / 5 ≤ 1 / grammar.partition (read n)
    exact div_le_div_of_nonneg_left (by norm_num) (grammar.partition_pos _) (partition_le n)
  have refresh : 1 / 5 ≤ (localWalk n).refreshKernel (classOf n) (classOf_surjective n) x (compactStart n) := by
    rw [ReversibleChain.refreshKernel, ite_eq_left cls]
    let value := (localWalk n).quotient (classOf n) (classOf_surjective n)
    have leOne : value.mass (classOf n x) ≤ 1 := by
      rw [← value.mass_sum]
      exact Finset.single_le_sum (fun b _ => (value.mass_pos b).le) (Finset.mem_univ _)
    change 1 / 5 ≤ (localWalk n).mass (compactStart n) / value.mass (classOf n x)
    exact mass.trans ((le_div_iff₀ (value.mass_pos _)).mpr
      (mul_le_of_le_one_right ((localWalk n).mass_pos (compactStart n)).le leOne))
  have first : 1 / 10 ≤ (oracleWalk n).kernel x (compactStart n) := by
    rw [oracleWalk, ReversibleChain.withRefresh_kernel]
    linarith only [refresh, (localWalk n).kernel_nonneg x (compactStart n)]
  have second : 1 / 4 ≤ (oracleWalk n).kernel (compactStart n) (compactGoal n) := by
    rw [oracleWalk, ReversibleChain.withRefresh_kernel, raw_compact_kernel]
    linarith only [(localWalk n).refreshKernel_nonneg (classOf n) (classOf_surjective n)
      (compactStart n) (compactGoal n)]
  refine le_trans ?_ ((oracleWalk n).mul_kernel_le_hitBy_two _ x (compactStart n) (compactGoal_mem n))
  have prod := mul_le_mul first second (by norm_num)
    ((oracleWalk n).kernel_nonneg x (compactStart n))
  norm_num at prod
  exact prod

/-- The reversible augmented walk reaches the same target in a uniform
number of two-step blocks, independent of the length of the discarded
argument. -/
theorem oracle_survival_le (n k : ℕ) (x : State n) :
    (oracleWalk n).survival (goal n) (2 * k) x ≤ (39 / 40 : ℝ) ^ k := by
  have bound := (oracleWalk n).survival_mul_le_geometric (goal n) 2
    (δ := 1 / 40) (by norm_num) (oracle_hitBy_two n) k x
  convert bound using 2
  norm_num

/-- A fixed positive penalty for failing the target test. -/
noncomputable def targetLoss (n : ℕ) (beta : ℝ) (x : State n) : ℝ :=
  if x ∈ goal n then 0 else beta

/-- The local-only posterior walk with the target test in its likelihood. -/
noncomputable def tiltedLocal (n : ℕ) (beta : ℝ) : ReversibleChain (State n) :=
  (localWalk n).tilt (targetLoss n beta)

/-- A nonnegative hard test penalty leaves the first-hit law exactly
unchanged. All moves from outside the target are neutral or downhill,
so Metropolis accepts them with their original probabilities. -/
theorem tiltedLocal_survival_eq (n t : ℕ) {beta : ℝ} (nonneg : 0 ≤ beta) (x : State n) :
    (tiltedLocal n beta).survival (goal n) t x = (localWalk n).survival (goal n) t x := by
  classical
  let C := localWalk n
  let D := tiltedLocal n beta
  have off (x : State n) (hx : x ∉ goal n) (y : State n) (hne : x ≠ y) : D.kernel x y = C.kernel x y := by
    apply C.tilt_kernel_eq_of_loss_le (targetLoss n beta) hne
    unfold targetLoss
    rw [ite_eq_right hx]
    split
    · exact nonneg
    · exact le_rfl
  have row (x : State n) (hx : x ∉ goal n) (y : State n) : D.kernel x y = C.kernel x y := by
    by_cases hne : x = y
    · subst y
      have diagP := Finset.sum_erase_add (s := Finset.univ) (D.kernel x) (Finset.mem_univ x)
      have diagC := Finset.sum_erase_add (s := Finset.univ) (C.kernel x) (Finset.mem_univ x)
      rw [D.kernel_sum] at diagP
      rw [C.kernel_sum] at diagC
      have eq : (∑ y ∈ Finset.univ.erase x, D.kernel x y) = ∑ y ∈ Finset.univ.erase x, C.kernel x y :=
        Finset.sum_congr rfl fun y hy => off x hx y (Finset.mem_erase.mp hy).1.symm
      linarith only [diagP, diagC, eq]
    · exact off x hx y hne
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    by_cases hx : x ∈ goal n
    · simp only [ReversibleChain.survival, ite_eq_left hx]
    · simp only [ReversibleChain.survival, ite_eq_right hx, ih]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact congrArg (fun k => k * C.survival (goal n) t y) (row x hx y)

private theorem largeStart_not_mem (n : ℕ) : largeStart n ∉ goal n := by
  simp [largeStart, read, goal, targets, pending, largeTarget]

/-- Even after tilting toward the target, the local walk from the large
start inherits the same exponential hitting barrier at fixed penalty. -/
theorem tiltedLocal_hitBy_le (n t : ℕ) (beta : ℝ) :
    (tiltedLocal n beta).hitBy (goal n) t (largeStart n) ≤
      (t + 1 : ℝ) * (Real.exp beta * (1 / 2 : ℝ) ^ n) := by
  have closed (x : State n) (hx : (read n x).appCount = n + 2)
      (y : State n) (hy : (read n y).appCount ≠ n + 2) :
      (tiltedLocal n beta).kernel x y = 0 := by
    have ne : x ≠ y := fun eq => hy (eq ▸ hx)
    rw [ReversibleChain.kernel, tiltedLocal, ReversibleChain.tilt, ReversibleChain.reweight,
      (localWalk n).reweightOn_flow_ne _ _ _ _ _ ne]
    change ((localWalk n).flow x y * _ / _) / _ = 0
    rw [← (localWalk n).mass_mul_kernel x y, local_invariant n x y hx hy, mul_zero, zero_mul, zero_div, zero_div]
  rw [(tiltedLocal n beta).hitBy_eq_of_invariant (goal n) {largeGoal n}
    {x | (read n x).appCount = n + 2} closed (agrees_on_large n) t (x := largeStart n) (pending_size n 0)]
  refine ((tiltedLocal n beta).hitBy_le_of_stationary_mass {largeGoal n} t (largeStart n)).trans_eq ?_
  simp only [Finset.sum_singleton, tiltedLocal, localWalk, grammar.tilt_leafWalk_mass,
    start_weight, target_weight, targetLoss, largeStart_not_mem, largeGoal_mem, ite_true, ite_false,
    neg_zero, Real.exp_zero, mul_one]
  rw [Real.exp_neg]
  have zPos : 0 < ∑ y : State n, grammar.weight (read n y) *
      Real.exp (-(if y ∈ goal n then 0 else beta)) :=
    Finset.sum_pos (fun y _ => mul_pos (grammar.weight_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have pow : (1 / 16 : ℝ) ^ (n + 2) ≠ 0 := by positivity
  field_simp [(Real.exp_pos beta).ne', zPos.ne']

/-- A sufficiently large fixed likelihood penalty makes the posterior
assign more than half its mass to the target set for every padding length. -/
theorem tiltedLocal_target_majority (n : ℕ) {beta : ℝ} (strong : 5 < Real.exp beta) :
    1 / 2 < ∑ x ∈ goal n, (tiltedLocal n beta).mass x := by
  classical
  let weight (x : State n) := grammar.weight (read n x) * Real.exp (-targetLoss n beta x)
  let z := ∑ x, weight x
  have zPos : 0 < z :=
    Finset.sum_pos (fun x _ => mul_pos (grammar.weight_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have target : 1 ≤ ∑ x ∈ goal n, weight x := by
    have small : weight (compactGoal n) = 1 := by
      change grammar.weight .s * Real.exp (-(if compactGoal n ∈ goal n then 0 else beta)) = 1
      rw [ite_eq_left (compactGoal_mem n), neg_zero, Real.exp_zero, mul_one]
      rfl
    rw [← small]
    exact Finset.single_le_sum (f := weight)
      (fun x _ => (mul_pos (grammar.weight_pos (read n x)) (Real.exp_pos (-targetLoss n beta x))).le)
      (compactGoal_mem n)
  have outside : (∑ x ∈ (goal n)ᶜ, weight x) < 1 := by
    calc
      _ = (∑ x ∈ (goal n)ᶜ, grammar.weight (read n x)) * Real.exp (-beta) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by simp [weight, targetLoss, Finset.mem_compl.mp hx]
      _ ≤ 5 * Real.exp (-beta) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => (grammar.weight_pos (read n x)).le)).trans (partition_le n)
      _ < _ := by rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_lt_one (Real.exp_pos _)).mpr strong
  have split : (∑ x ∈ goal n, weight x) + (∑ x ∈ (goal n)ᶜ, weight x) = z :=
    Finset.sum_add_sum_compl _ _
  have form (x : State n) : (tiltedLocal n beta).mass x = weight x / z :=
    grammar.tilt_leafWalk_mass _ _ _
  rw [show (∑ x ∈ goal n, (tiltedLocal n beta).mass x) = (∑ x ∈ goal n, weight x) / z by
    simp only [form, Finset.sum_div]]
  apply (lt_div_iff₀ zPos).mpr
  linarith only [split, target, outside]

end Hstar.Diffusion.CompressionExample
