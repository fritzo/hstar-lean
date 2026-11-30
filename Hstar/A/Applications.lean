module

public import Hstar.A.Definable
import Hstar.AdjointPairs
import Hstar.ExactDensity

/-! Exact head-context elimination for the finite implementation of A. -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Observation.Behavior

/-- The verified finite implementation of the specified pair supremum. -/
def aConstructor : Behavior := Algebra.denote .aConstructor

theorem aConstructor_trace_iff (args : List Code) :
    args ∈ aConstructor.traces ↔ ∃ r s : Behavior, Algebra.Admissible r s ∧
      args ∈ (Algebra.pair r s).traces := by
  change args ∈ (Completion.embed (Algebra.denote .aConstructor)).carrier ↔ _
  rw [Completion.aConstructor_eq_A]
  exact Completion.mem_A args

theorem pair_le_aConstructor {r s : Behavior} (h : Algebra.Admissible r s) :
    Algebra.pair r s ≤ aConstructor := by
  apply (traces_le_iff _ _).mp
  intro args hargs
  exact (aConstructor_trace_iff args).mpr ⟨r, s, h, hargs⟩

private theorem traces_app_code_iff (f : Behavior) (x : Code) (args : List Code) :
    args ∈ (app f (ofCode x)).traces ↔ x :: args ∈ f.traces := by
  induction f using Quotient.inductionOn with | h f
  change Probe (.app f x) args ↔ Probe f (x :: args)
  exact probe_app f x args

theorem aConstructor_callback_trace_iff (f : Behavior) (args : List Code) :
    args ∈ (app aConstructor f).traces ↔ ∃ r s : Behavior, Algebra.Admissible r s ∧
      args ∈ (app (app f r) s).traces := by
  induction f using Quotient.inductionOn with | h f
  change args ∈ (app aConstructor (ofCode f)).traces ↔
    ∃ r s : Behavior, Algebra.Admissible r s ∧ args ∈ (app (app (ofCode f) r) s).traces
  rw [traces_app_code_iff, aConstructor_trace_iff]
  apply exists_congr
  intro r
  apply exists_congr
  intro s
  rw [← traces_app_code_iff, pair_apply]

private theorem traces_applyList_codes (f : Behavior) (xs args : List Code) :
    args ∈ (applyList f (xs.map ofCode)).traces ↔ xs ++ args ∈ f.traces := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, applyList, ih, traces_app_code_iff]
    rfl

theorem aConstructor_head_trace_iff (f : Behavior) (xs : List Behavior) (args : List Code) :
    args ∈ (applyList (app aConstructor f) xs).traces ↔
      ∃ r s : Behavior, Algebra.Admissible r s ∧
        args ∈ (applyList (app (app f r) s) xs).traces := by
  have hrep : ∃ cs : List Code, cs.map ofCode = xs := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨cs, rfl⟩ := ih
      induction x using Quotient.inductionOn with | h x
      exact ⟨x :: cs, rfl⟩
  obtain ⟨cs, rfl⟩ := hrep
  rw [traces_applyList_codes, aConstructor_callback_trace_iff]
  simp_rw [traces_applyList_codes]

/-- Head contexts preserve a covering of traces by a family of behaviors. -/
theorem head_trace_of_cover {ι : Sort*} {b : Behavior} {B : ι → Behavior}
    (h : ∀ args ∈ b.traces, ∃ i, args ∈ (B i).traces) (f : Behavior) (xs : List Behavior)
    {args : List Code} (ha : args ∈ (applyList (app b f) xs).traces) :
    ∃ i, args ∈ (applyList (app (B i) f) xs).traces := by
  have hrep : ∀ ys : List Behavior, ∃ cs : List Code, cs.map ofCode = ys := by
    intro ys
    induction ys with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨cs, rfl⟩ := ih
      induction x using Quotient.inductionOn with | h x
      exact ⟨x :: cs, rfl⟩
  obtain ⟨cs, rfl⟩ := hrep xs
  induction f using Quotient.inductionOn with | h f
  change args ∈ (applyList (app b (ofCode f)) (cs.map ofCode)).traces at ha
  rw [traces_applyList_codes, traces_app_code_iff] at ha
  obtain ⟨i, hi⟩ := h _ ha
  refine ⟨i, ?_⟩
  change args ∈ (applyList (app (B i) (ofCode f)) (cs.map ofCode)).traces
  rw [traces_applyList_codes, traces_app_code_iff]
  exact hi

/-- A callback followed by any fixed arguments is bounded exactly when
all admissible pair instances are bounded. -/
theorem aConstructor_head_le_iff (f : Behavior) (xs : List Behavior) (z : Behavior) :
    applyList (app aConstructor f) xs ≤ z ↔
      ∀ r s : Behavior, Algebra.Admissible r s →
        applyList (app (app f r) s) xs ≤ z := by
  simp_rw [← traces_le_iff]
  constructor
  · intro h r s hadm args ha
    exact h ((aConstructor_head_trace_iff f xs args).mpr ⟨r, s, hadm, ha⟩)
  · intro h args ha
    obtain ⟨r, s, hadm, ha⟩ := (aConstructor_head_trace_iff f xs args).mp ha
    exact h r s hadm ha

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

/-- Exact generated sections approximate TOP in every finite program context.
The same witness is used at every occurrence of its section. -/
theorem le_of_exact_sections (f z : Behavior)
    (h : ∀ p : PairData, GeneratedPair p → Algebra.comp p.1 p.2 = Algebra.denote .identity →
      app f p.2 ≤ z) : app f ⊤ ≤ z := by
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  let second : Behavior := app (Algebra.denote .k) (Algebra.denote .identity)
  have hs (r s : Behavior) : app (app second r) s = s := by
    change app (app (app (Algebra.denote .k) (Algebra.denote .identity)) r) s = s
    rw [k_apply, identity_apply]
  let g := Algebra.comp k (Algebra.comp f (evalAt second))
  have hg (r s : Behavior) : app g (Algebra.pair r s) = c.act (app f s) := by
    rw [comp_apply, comp_apply, evalAt_apply, pair_apply, hs, hk]
  have hn : app g (Algebra.pair ⊥ ⊤) ≠ ⊥ := by rwa [hg]
  obtain ⟨p, hp, he, hn⟩ := safety_generated.exactDense g hn
  rw [hg] at hn
  intro hz
  exact hn (((c.act_mono (h p hp he)).trans_eq hz).antisymm _root_.bot_le)

end Hstar.Observation.Behavior
