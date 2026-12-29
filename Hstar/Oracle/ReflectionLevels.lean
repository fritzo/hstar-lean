module

public import Hstar.Oracle.EquationReflection
public import Hstar.Oracle.HornFamilies
import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Iterated exclusion of counterexamples

Each successor asks whether every input fails the preceding judgment.
The base compares the two projections of a single result. Above the base
the predicates on parameters are closed under both conjunction and
disjunction, with explicit operations on their representing programs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "TOP" => embed (Top.top : Behavior)
local notation "BOT" => embed (⊥ : Behavior)

/-- Judgment zero compares two results. Judgment one is NoRoot. -/
def Holds : ℕ → Completion → Prop
  | 0, e => app hd e = app tl e
  | n + 1, e => ∀ x, ¬ Holds n (app e x)

theorem holds_step (n : ℕ) (e : Completion) :
    Holds (n + 1) e ↔ ∀ x, ¬ Holds n (app e x) := Iff.rfl

theorem holds_one (e : Completion) : Holds 1 e ↔ NoRoot e := Iff.rfl

/-- Read a predicate on a pair of arguments from its curried form. -/
def uncurryAt (f y : Completion) := app (app S (comp f hd)) y

def promote : ℕ → Completion → Completion
  | 0, e =>
    let f := concrete.push (comp hd e) (comp tl e)
    let g := concrete.push (comp tl e) (comp hd e)
    app Horn.curryConsumer (concrete.push (probe f g) (app K (pair TOP BOT)))
  | n + 1, e => app Horn.curryConsumer (promote n (uncurryAt e tl))

theorem promote_at (n : ℕ) (e x : Completion) :
    Holds (n + 1) (app (promote n e) x) ↔ Holds n (app e x) := by
  induction n generalizing e x with
  | zero =>
    let f := concrete.push (comp hd e) (comp tl e)
    let g := concrete.push (comp tl e) (comp hd e)
    have eq : Holds 0 (app e x) ↔ app f x ≤ app g x := by
      simp only [Holds, f, g, push_at, comp_apply, Shallow.pair_le_iff, le_antisymm_iff]
    rw [eq, ← not_not (a := app f x ≤ app g x), not_le_iff]
    simp only [promote, Nat.zero_add, holds_one, NoRoot, Horn.curry_at, push_at, hd_pair, tl_pair,
      k_apply, not_exists, f, g]
  | succ n ih =>
    rw [promote, Holds]
    simp only [Horn.curry_at, ih, uncurryAt, subs_apply, comp_apply, hd_pair, tl_pair]
    rfl

/-- Nested products combine two equations at the same parameter. -/
def both (f g : Completion) := concrete.push
  (concrete.push (comp hd f) (comp hd g)) (concrete.push (comp tl f) (comp tl g))

theorem both_at (f g x : Completion) :
    Holds 0 (app (both f g) x) ↔ Holds 0 (app f x) ∧ Holds 0 (app g x) := by
  simp only [both, Holds, push_at, comp_apply, hd_pair, tl_pair, Cut.OpenModel.pair_eq]

/-- To refute a conjunction, choose one branch with a validated Scott
numeral, then supply a counterexample to that branch. -/
def chooseBranch (f g : Completion) :=
  let t := comp hd tl
  let y := comp tl tl
  let u := app (app S (comp f hd)) y
  let v := app (app S (comp g hd)) y
  app (app S (app (app S t) u)) (comp K v)

private theorem branch_at (f g x w : Completion) {i : ℕ} (hi : app hd w = Cut.numeral i) :
    app (chooseBranch f g) (pair x w) =
      app (app (if i = 0 then f else g) x) (app tl w) := by
  simp only [chooseBranch, subs_apply, comp_apply, hd_pair, tl_pair, hi]
  cases i with
  | zero => exact k_apply _ _
  | succ i =>
    have next (a b : Completion) : app (app (Cut.numeral (i+1)) a) b =
        app b (Cut.numeral i) := by
      unfold Cut.numeral
      approximate_completion
      exact PartrecCompiler.num_succ_apply _ _ _
    rw [next, k_apply, ite_eq_right (Nat.succ_ne_zero _)]

def checkTag :=
  let t := comp hd tl
  both (concrete.push (comp (embed DiscreteTestable.nat.cast) t) t)
    (concrete.push (comp (embed DiscreteTestable.nat.test) t) (app K I))

theorem checkTag_at (x w : Completion) :
    Holds 0 (app checkTag (pair x w)) ↔ ∃ n, app hd w = Cut.numeral n := by
  rw [← Cut.number_iff, checkTag, both_at]
  simp only [Cut.number, Holds, push_at, hd_pair, tl_pair, comp_apply, k_apply]

def bothOne (f g : Completion) :=
  app Horn.curryConsumer (both checkTag (chooseBranch f g))

theorem bothOne_at (f g x : Completion) :
    Holds 1 (app (bothOne f g) x) ↔ Holds 1 (app f x) ∧ Holds 1 (app g x) := by
  rw [bothOne, Holds]
  simp only [Horn.curry_at, both_at, checkTag_at]
  constructor
  · intro h
    constructor
    · intro y hy
      apply h (pair (Cut.numeral 0) y)
      have e := hd_pair (Cut.numeral 0) y
      exact ⟨⟨0,e⟩, by rw [branch_at _ _ _ _ e, tl_pair, ite_eq_left rfl]; exact hy⟩
    intro y hy
    apply h (pair (Cut.numeral 1) y)
    have e := hd_pair (Cut.numeral 1) y
    exact ⟨⟨1,e⟩, by rw [branch_at _ _ _ _ e, tl_pair, ite_eq_right Nat.one_ne_zero]; exact hy⟩
  rintro ⟨l,r⟩ w ⟨⟨i,hi⟩,bad⟩
  rw [branch_at _ _ _ _ hi] at bad
  split at bad
  · exact l _ bad
  exact r _ bad

/-- The flag selects disjunction at positive levels. At zero only
conjunction is required. -/
def combine : ℕ → Bool → Completion → Completion → Completion
  | 0, _, f, g => both f g
  | 1, false, f, g => bothOne f g
  | n + 1, true, f, g => app Horn.curryConsumer
    (combine n false (uncurryAt f (comp hd tl)) (uncurryAt g (comp tl tl)))
  | n + 2, false, f, g => app Horn.curryConsumer
    (combine (n + 1) true (uncurryAt f tl) (uncurryAt g tl))

private def Correct (n : ℕ) (b : Bool) (op : Prop → Prop → Prop) :=
  ∀ f g x, Holds n (app (combine n b f g) x) ↔ op (Holds n (app f x)) (Holds n (app g x))

private theorem disj {n : ℕ} (h : Correct n false And) : Correct (n + 1) true Or := by
  intro f g x
  rw [combine, Holds, Holds, Holds]
  unfold Correct at h
  simp only [Horn.curry_at, h, uncurryAt, subs_apply, comp_apply, hd_pair, tl_pair]
  constructor
  · intro hyp
    by_cases left : ∀ y, ¬ Holds n (app (app f x) y)
    · exact .inl left
    obtain ⟨y,hy⟩ := not_forall.mp left
    refine .inr fun z hz => hyp (pair y z) ?_
    rw [hd_pair, tl_pair]
    exact ⟨not_not.mp hy, hz⟩
  rintro (l|r) w ⟨hy,hz⟩
  · exact l _ hy
  exact r _ hz

private theorem correct (n : ℕ) :
    Correct (n + 1) false And ∧ Correct (n + 1) true Or := by
  induction n with
  | zero => exact ⟨bothOne_at, disj (n := 0) both_at⟩
  | succ n ih =>
    refine ⟨?_, disj ih.1⟩
    intro f g x
    have dis := ih.2
    unfold Correct at dis
    rw [combine]
    simp only [holds_step (n + 1)]
    simp only [Horn.curry_at, dis, uncurryAt, subs_apply, comp_apply, hd_pair, tl_pair,
      not_or, forall_and]

theorem combine_and (n : ℕ) (f g x : Completion) :
    Holds n (app (combine n false f g) x) ↔ Holds n (app f x) ∧ Holds n (app g x) := by
  cases n with
  | zero => exact both_at _ _ _
  | succ n => exact (correct n).1 _ _ _

theorem combine_or (n : ℕ) (f g x : Completion) :
    Holds (n + 1) (app (combine (n + 1) true f g) x) ↔
      Holds (n + 1) (app f x) ∨ Holds (n + 1) (app g x) := (correct n).2 _ _ _

def Defines (n : ℕ) (P : Completion → Prop) :=
  ∃ e, ∀ x, P x ↔ Holds n (app e x)

variable {P Q : Completion → Prop} {n : ℕ}

theorem Defines.of_eq (f g : Completion) : Defines 0 (fun x => app f x = app g x) := by
  exact ⟨concrete.push f g, fun x => by rw [Holds, push_at, hd_pair, tl_pair]⟩

theorem Defines.precomp (h : Defines n P) (f : Completion) :
    Defines n (fun x => P (app f x)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨comp e f, fun x => by rw [comp_apply]; exact he _⟩

theorem Defines.congr (h : Defines n P) (e : ∀ x, P x ↔ Q x) : Defines n Q := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, fun x => (e x).symm.trans (hf x)⟩

/-- Abstract exactly one input, leaving the parameter in scope. -/
theorem Defines.exclude (h : Defines n P) :
    Defines (n + 1) (fun x => ∀ y, ¬ P (pair x y)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨app Horn.curryConsumer e, fun x => by simp only [Holds, Horn.curry_at, he]⟩

theorem Defines.neg (h : Defines n P) : Defines (n + 1) (fun x => ¬ P x) := by
  obtain ⟨e,he⟩ := h
  exact ⟨comp K e, fun x => by simp only [Holds, he, comp_apply, k_apply, forall_const]⟩

theorem Defines.raise (h : Defines n P) : Defines (n + 1) P := by
  obtain ⟨e,he⟩ := h
  exact ⟨promote n e, fun x => (he x).trans (promote_at _ _ _).symm⟩

theorem Defines.weaken (h : Defines n P) {m : ℕ} (le : n ≤ m) : Defines m P := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem Defines.and (hp : Defines n P) (hq : Defines n Q) :
    Defines n (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨combine n false f g, fun x => by simp only [combine_and, hf, hg]⟩

theorem Defines.or (hp : Defines (n + 1) P) (hq : Defines (n + 1) Q) :
    Defines (n + 1) (fun x => P x ∨ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  exact ⟨combine (n + 1) true f g, fun x => by simp only [combine_or, hf, hg]⟩

end Hstar.Observation.Completion.Reflection
