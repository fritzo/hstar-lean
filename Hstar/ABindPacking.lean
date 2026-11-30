module

public import Hstar.GenericABind.Markers
import Mathlib.Data.List.OfFn

/-! Width-indexed section families for the generic head replay.

The replay uses a section only through its selector slot and through two
kinds of fixed argument stacks: one reads the payload and one reads a
single field. The flat field boxes `pack` are the default instance. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open ABindFieldBoxes

/-- An arity test: a stack with BOT in the selector slot of width `n`,
followed by the convergence test. -/
def ArityTest (n : Nat) (d : Behavior) : Prop :=
  ∃ probe : List Behavior, probe[n]? = some ⊥ ∧ d = Algebra.comp div (stackMap probe)

theorem ArityTest.preservesJoin {n : Nat} {d : Behavior} (h : ArityTest n d) : PreservesJoin d := by
  obtain ⟨_, _, rfl⟩ := h
  exact comp_preservesJoin div_preservesJoin (stackMap_preservesJoin _)

theorem ArityTest.safe {sec : Nat → Behavior}
    (sec_bot : ∀ {n : Nat} (x : Behavior) {xs : List Behavior}, xs[n]? = some ⊥ →
      applyList (app (sec n) x) xs = ⊥)
    {n : Nat} {d : Behavior} (h : ArityTest n d) (x : Behavior) : app d (app (sec n) x) = ⊥ := by
  obtain ⟨probe, hk, rfl⟩ := h
  rw [Behavior.comp_apply, stackMap_apply, sec_bot x hk, div_bot]

/-- Arity tests reject any section whose selector slot is not `n`, using a
TOP selector at that slot. -/
theorem ArityTest.reject {sec : Nat → Behavior}
    (sec_top : ∀ {n : Nat} (x : Behavior) {xs : List Behavior}, xs[n]? = some TOP →
      applyList (app (sec n) x) xs = TOP)
    {n k live : Nat} (hk : k < n) (hn : n < live) :
    ∃ (d : Behavior) (stack : List Behavior), ArityTest n d ∧ live < stack.length ∧
      stack.take k = List.replicate k TOP ∧ (∀ x, applyList x stack = TOP → app d x = TOP) ∧
      ∀ (w : Nat) (x : Behavior) (front : List Behavior) (j : Nat), j < live →
        front.length + (live - j) = w → applyList (app (sec w) x) (front ++ stack.drop j) = TOP := by
  let stack := clock (List.replicate k TOP) n live
  refine ⟨_, stack, ⟨stack, clock_kill _ _ _ (by simp; omega), rfl⟩, ?_, ?_, ?_, ?_⟩
  · have hl : (List.replicate k TOP).length ≤ live := by simp; omega
    exact (List.getElem?_eq_some_iff.mp (clock_live (List.replicate k TOP) n live hl (by omega))).1
  · simpa using clock_prefix (List.replicate k TOP) n live
  · intro x hx
    rw [Behavior.comp_apply, stackMap_apply, hx, div_top]
  · intro w x front j hj hw
    apply sec_top
    have hl : (List.replicate k TOP).length ≤ live := by simp; omega
    have hlive := clock_live (List.replicate k TOP) n live hl (by omega)
    have hlt := (List.getElem?_eq_some_iff.mp hlive).1
    rw [List.getElem?_append_right (by omega), List.getElem?_drop, ← hlive]
    congr 1
    omega

/-- A width-indexed family of field-storing sections. `sec n x` accepts
`n` fields and then a selector; BOT and TOP selectors are absorbing. -/
class Packing where
  sec : Nat → Behavior
  /-- Arguments after the fields that read back the payload. -/
  payload : Nat → List Behavior
  /-- Arguments after the fields that apply a discriminator to one field. -/
  fieldTail : (n : Nat) → Fin n → Behavior → List Behavior
  /-- Arguments that remain applied to the discriminator's result. -/
  fieldPost : (n : Nat) → Fin n → List Behavior
  sec_top {n : Nat} (x : Behavior) {xs : List Behavior} (h : xs[n]? = some TOP) :
    applyList (app (sec n) x) xs = TOP
  sec_bot {n : Nat} (x : Behavior) {xs : List Behavior} (h : xs[n]? = some ⊥) :
    applyList (app (sec n) x) xs = ⊥
  sec_payload {n : Nat} (x : Behavior) {fields : List Behavior} (h : fields.length = n) :
    applyList (app (sec n) x) (fields ++ payload n) = x
  sec_field {n : Nat} (i : Fin n) (d x : Behavior) {fields : List Behavior} {y : Behavior}
    (hlen : fields.length = n) (hy : fields[i.val]? = some y) :
    applyList (app (sec n) x) (fields ++ fieldTail n i d) = applyList (app d y) (fieldPost n i)
  fieldTail_mono {n : Nat} (i : Fin n) {d e : Behavior} (h : d ≤ e) :
    List.Forall₂ (· ≤ ·) (fieldTail n i d) (fieldTail n i e)
  /-- Tests that reject sections whose selector lies beyond slot `n`. -/
  RejectTest : Nat → Behavior → Prop
  rejectTest_safe {n : Nat} {d : Behavior} (h : RejectTest n d) (x : Behavior) :
    app d (app (sec n) x) = ⊥
  rejectTest_preservesJoin {n : Nat} {d : Behavior} (h : RejectTest n d) : PreservesJoin d
  /-- A rejection stack, after `k` TOP binders, sends every section whose
  selector reaches stack slot `live` to TOP. The slot is beyond `n` but
  within a factor-two band. -/
  reject {n k live : Nat} (hk : k < n) (hn : n < live) (hb : live + k + 1 < 2 * n) :
    ∃ (d : Behavior) (stack : List Behavior), RejectTest n d ∧ live < stack.length ∧
      stack.take k = List.replicate k TOP ∧ (∀ x, applyList x stack = TOP → app d x = TOP) ∧
      ∀ (w : Nat) (x : Behavior) (front : List Behavior) (j : Nat), j < live →
        front.length + (live - j) = w → applyList (app (sec w) x) (front ++ stack.drop j) = TOP

namespace Packing

variable [Packing]

/-- The basic retraction reads the payload after putting TOP in all fields. -/
def decode (n : Nat) : Behavior :=
  stackMap ((List.ofFn (fun _ : Fin n => (TOP : Behavior))).reverse ++ payload n)

/-- Each test kills every unmodified section value. -/
def SafeTest (n : Nat) (test : Behavior) : Prop :=
  ∀ x, app test (app (sec n) x) = ⊥

/-- A shared retraction with any finite number of safe tests. -/
def retraction (n : Nat) (tests : List Behavior) : Behavior :=
  tests.foldr (· ⊔ ·) (decode n)

theorem decode_apply (n : Nat) (x : Behavior) :
    app (decode n) x = applyList x (List.replicate n TOP ++ payload n) := by
  rw [decode, stackMap_apply]
  simp only [List.ofFn_const, List.reverse_replicate]

theorem decode_section (n : Nat) (x : Behavior) : app (decode n) (app (sec n) x) = x := by
  rw [decode_apply, sec_payload x (List.length_replicate)]

theorem decode_top (n : Nat) : app (decode n) TOP = TOP := by
  rw [decode_apply, applyList_top]

theorem decode_le_retraction (n : Nat) (tests : List Behavior) :
    decode n ≤ retraction n tests := by
  induction tests with
  | nil => exact le_rfl
  | cons t ts ih => exact ih.trans le_sup_right

theorem test_le_retraction {n : Nat} {tests : List Behavior} {t : Behavior}
    (h : t ∈ tests) : t ≤ retraction n tests := by
  induction tests with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem retraction_preservesJoin (n : Nat) (tests : List Behavior)
    (h : ∀ t ∈ tests, PreservesJoin t) : PreservesJoin (retraction n tests) := by
  induction tests with
  | nil => exact stackMap_preservesJoin _
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have htail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    intro x y
    change app (t ⊔ retraction n ts) (x ⊔ y) =
      app (t ⊔ retraction n ts) x ⊔ app (t ⊔ retraction n ts) y
    simp only [sup_app, ht x y, htail x y]
    ac_rfl

/-- Every test may be exercised in the same observation, while
cancellation remains exact on all section inputs. -/
theorem retraction_exact (n : Nat) (tests : List Behavior)
    (hsafe : ∀ test ∈ tests, SafeTest n test) :
    Algebra.comp (retraction n tests) (sec n) = (Algebra.denote .identity : Behavior) := by
  apply Observation.Behavior.ext
  intro x
  rw [Observation.Behavior.comp_apply, Observation.Behavior.identity_apply]
  induction tests with
  | nil => exact decode_section n x
  | cons test tests ih =>
    change app (test ⊔ retraction n tests) (app (sec n) x) = x
    rw [sup_app, hsafe test (by simp) x, ih (fun t ht => hsafe t (by simp [ht])), bot_sup_eq]

theorem arityTest_safe (n : Nat) : SafeTest n (arityTest n) := by
  intro x
  have h := sec_bot (n := n) x (xs := List.replicate n TOP ++ [⊥])
    (by rw [List.getElem?_append_right (by simp)]; simp)
  rw [applyList_append] at h
  rw [arityTest_apply]
  change app div (applyList (applyList (app (sec n) x) (List.replicate n TOP)) [⊥]) = ⊥
  rw [h, div_bot]

end Packing

/-- Binders are TOP, except a focused binder, which is a section of BOT. -/
def rigidValue [Packing] (budget : Nat) (v : Nat → Bool) (a : Nat) : Behavior :=
  if v a then app (Packing.sec ((Label.rigid a).width budget)) ⊥ else TOP

theorem post_mono (n : Nat) {d e : Behavior} (h : d ≤ e) : Polynomial.post n d ≤ Polynomial.post n e := by
  induction n with
  | zero => exact h
  | succ n ih => exact app_mono le_rfl ih

/-- The flat field boxes `λx a₁ … aₙ k. k x a₁ … aₙ`. -/
instance flatPacking : Packing where
  sec := pack
  payload n := [payloadSelector n]
  fieldTail n i d := [fieldSelectorAt n i d]
  fieldPost _ _ := []
  sec_top x _ h := pack_stack_top x _ h
  sec_bot x _ h := pack_stack_bot x _ h
  sec_payload x fields h := by
    rw [pack_stack _ x _ fields [] h]
    obtain ⟨env, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields h
    exact payloadSelector_apply _ x env
  sec_field i d x fields y hlen hy := by
    rw [pack_stack _ x _ fields [] hlen]
    exact fieldSelectorAt_apply _ i d x fields hlen y hy
  fieldTail_mono i _ _ h := .cons (by
    rw [fieldSelectorAt_def, fieldSelectorAt_def]
    exact app_mono (post_mono _ h) le_rfl) .nil
  RejectTest := ArityTest
  rejectTest_safe h x := ArityTest.safe (fun x _ h => pack_stack_bot x _ h) h x
  rejectTest_preservesJoin h := h.preservesJoin
  reject hk hn _ := ArityTest.reject (fun x _ h => pack_stack_top x _ h) hk hn

@[simp] theorem flat_sec (n : Nat) : (Packing.sec n : Behavior) = pack n := rfl

theorem flat_decode (n : Nat) : (Packing.decode n : Behavior) = decode n := by
  apply Observation.Behavior.ext
  intro x
  rw [Packing.decode_apply, ABindFieldBoxes.decode_apply]
  rfl

theorem flat_retraction (n : Nat) (tests : List Behavior) :
    (Packing.retraction n tests : Behavior) = retraction n tests := by
  induction tests with
  | nil => exact flat_decode n
  | cons t ts ih =>
    change t ⊔ Packing.retraction n ts = retraction n (t :: ts)
    rw [ih]
    rfl

theorem flat_safeTest (n : Nat) (t : Behavior) : Packing.SafeTest n t ↔ SafeTest n t := Iff.rfl

end Hstar.GenericABind
