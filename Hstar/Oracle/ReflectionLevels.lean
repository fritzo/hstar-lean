module

public import Hstar.Oracle.EquationReflection
import Hstar.Oracle.HornFamilies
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

theorem holds_one (e : Completion) : Holds 1 e ↔ NoRoot e := Iff.rfl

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

/-- An equation can be promoted by excluding an observer separating
the pair of outputs from its swap. -/
theorem Defines.one_of_zero (h : Defines 0 P) : Defines 1 P := by
  obtain ⟨e,he⟩ := h
  let f := concrete.push (comp hd e) (comp tl e)
  let g := concrete.push (comp tl e) (comp hd e)
  have eq (x) : P x ↔ app f x ≤ app g x := by
    simp only [he, Holds, f, g, push_at, comp_apply, Shallow.pair_le_iff, le_antisymm_iff]
  let test := concrete.push (probe f g) (app K (pair TOP BOT))
  refine ⟨app Horn.curryConsumer test, fun x => ?_⟩
  rw [eq, ← not_not (a := app f x ≤ app g x), not_le_iff]
  simp only [holds_one, NoRoot, Horn.curry_at, test, push_at, hd_pair, tl_pair, k_apply,
    not_exists]

/-- Raising a level preserves all previously expressible predicates. -/
theorem Defines.raise (h : Defines n P) : Defines (n + 1) P := by
  induction n generalizing P with
  | zero => exact h.one_of_zero
  | succ n ih =>
    obtain ⟨f,hf⟩ := h
    let q := app (app S (comp f hd)) tl
    have hq : Defines n (fun x => Holds n (app q x)) := ⟨q, fun _ => Iff.rfl⟩
    apply (ih hq).exclude.congr
    intro x
    simp only [q, subs_apply, comp_apply, hd_pair, tl_pair, hf, Holds]

theorem Defines.weaken (h : Defines n P) {m : ℕ} (le : n ≤ m) : Defines m P := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem Defines.and_zero (hp : Defines 0 P) (hq : Defines 0 Q) :
    Defines 0 (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  apply (Defines.of_eq (concrete.push (comp hd f) (comp hd g))
    (concrete.push (comp tl f) (comp tl g))).congr
  intro x
  simp only [hf, hg, Holds, push_at, comp_apply, Cut.OpenModel.pair_eq]

/-- To refute a conjunction, choose one branch with a validated Scott
numeral, then supply a counterexample to that branch. -/
private def chooseBranch (f g : Completion) :=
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

theorem Defines.and_one (hp : Defines 1 P) (hq : Defines 1 Q) :
    Defines 1 (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  let t := comp hd tl
  have valid : Defines 0 (fun u => Cut.number (app t u)) := by
    apply ((Defines.of_eq (comp (embed DiscreteTestable.nat.cast) t) t).and_zero
      (Defines.of_eq (comp (embed DiscreteTestable.nat.test) t) (app K I))).congr
    intro u
    simp only [Cut.number, comp_apply, k_apply]
  have bad : Defines 0 (fun u => Holds 0 (app (chooseBranch f g) u)) :=
    ⟨_, fun _ => Iff.rfl⟩
  apply (valid.and_zero bad).exclude.congr
  intro x
  simp only [t, comp_apply, tl_pair, Cut.number_iff, hf, hg]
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

private def ClosedUnder (n : ℕ) (op : Prop → Prop → Prop) :=
  ∀ {P Q}, Defines n P → Defines n Q → Defines n (fun x => op (P x) (Q x))

private theorem or_of_and (h : ClosedUnder n And) : ClosedUnder (n + 1) Or := by
  rintro P Q ⟨f,hf⟩ ⟨g,hg⟩
  let u := app (app S (comp f hd)) (comp hd tl)
  let v := app (app S (comp g hd)) (comp tl tl)
  have hu : Defines n (fun w => Holds n (app u w)) := ⟨u, fun _ => Iff.rfl⟩
  have hv : Defines n (fun w => Holds n (app v w)) := ⟨v, fun _ => Iff.rfl⟩
  apply (h hu hv).exclude.congr
  intro x
  simp only [u, v, subs_apply, comp_apply, hd_pair, tl_pair, hf, hg, Holds]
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

private theorem and_of_or (h : ClosedUnder n Or) : ClosedUnder (n + 1) And := by
  rintro P Q ⟨f,hf⟩ ⟨g,hg⟩
  let u := app (app S (comp f hd)) tl
  let v := app (app S (comp g hd)) tl
  have hu : Defines n (fun w => Holds n (app u w)) := ⟨u, fun _ => Iff.rfl⟩
  have hv : Defines n (fun w => Holds n (app v w)) := ⟨v, fun _ => Iff.rfl⟩
  apply (h hu hv).exclude.congr
  intro x
  simp only [u, v, subs_apply, comp_apply, hd_pair, tl_pair, hf, hg, Holds, not_or, forall_and]

private theorem closed (n : ℕ) : ClosedUnder (n + 1) And ∧ ClosedUnder (n + 1) Or := by
  induction n with
  | zero => exact ⟨fun h k => h.and_one k, or_of_and (n := 0) fun h k => h.and_zero k⟩
  | succ n ih => exact ⟨and_of_or ih.2, or_of_and ih.1⟩

theorem Defines.and (hp : Defines n P) (hq : Defines n Q) :
    Defines n (fun x => P x ∧ Q x) := by
  cases n with
  | zero => exact hp.and_zero hq
  | succ n => exact (closed n).1 hp hq

theorem Defines.or (hp : Defines (n + 1) P) (hq : Defines (n + 1) Q) :
    Defines (n + 1) (fun x => P x ∨ Q x) := (closed n).2 hp hq

end Hstar.Observation.Completion.Reflection
