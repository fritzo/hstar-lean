module

public import Hstar.KernelQuote.Convergence
public import Hstar.KernelQuote.Selectors
import Hstar.KernelQuote.Literal
import Hstar.Pair.JoinObstruction
import Mathlib.Data.Fintype.Pi

/-! # Which program operations survive a finite selection? -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
local notation "BOT" => Term.bottom
open Observation.Completion.Reflection.Work

/-! ## Conjunction tests for a set of required selectors -/

namespace Table
variable {n m : Nat}

/-- Abstract a fixed list of arguments over its function. -/
def feed : List Term → Term
  | [] => .identity
  | x :: xs => (feed xs).comp (.s ▹ .identity ▹ (.k ▹ x))

theorem feed_apply (xs : List Term) (p : Term) :
    val (feed xs) ◇ val p = val (Development.spine p xs) := by
  induction xs generalizing p with
  | nil => exact Algebra.identity_apply _
  | cons x xs ih =>
    have h : val (.s ▹ .identity ▹ (.k ▹ x)) ◇ val p = val (p ▹ x) := by
      change Algebra.app (Algebra.app (Algebra.app (val .s) (val .identity))
        (Algebra.app (val .k) (val x))) (val p) = _
      rw [Algebra.s_apply,Algebra.identity_apply,Algebra.k_apply]
      rfl
    rw [feed]
    change Algebra.app (Algebra.comp (val (feed xs))
      (val (.s ▹ .identity ▹ (.k ▹ x)))) (val p) = _
    rw [Algebra.comp_apply]
    change val (feed xs) ◇ (val (.s ▹ .identity ▹ (.k ▹ x)) ◇ val p) = _
    rw [h]
    exact ih _

def probe (i : Fin n) :=
  feed (List.ofFn fun j => if j = i then .identity else BOT)

theorem probe_on (p : Fin n → Bool) (i : Fin n) (h : p i = true) :
    val (probe i) ◇ val (code p) = val .identity := by
  rw [probe,feed_apply]
  apply le_antisymm
  · rw [← dispatch,dispatch_le]
    intro j _
    split
    · exact le_rfl
    rw [denote_bottom]
    exact bot_le
  rw [← dispatch]
  have k := (dispatch_le p (fun j => if j = i then .identity else BOT) _).mp le_rfl i h
  rwa [ite_eq_left rfl] at k

theorem probe_off (p : Fin n → Bool) (i : Fin n) (h : p i ≠ true) :
    val (probe i) ◇ val (code p) = ⊥ := by
  rw [probe,feed_apply]
  exact not_not.mp ((bit p i).not.mpr h)

def gate (v : Term) : List (Fin n) → Term
  | [] => .k ▹ v
  | i :: is => .s ▹ probe i ▹ gate v is

theorem gate_step (v : Term) (i : Fin n) (is : List (Fin n)) (x : Behavior) :
    val (gate v (i :: is)) ◇ x =
      (val (probe i) ◇ x) ◇ (val (gate v is) ◇ x) :=
  Algebra.s_apply (val (probe i)) (val (gate v is)) x

theorem gate_on (v : Term) (p : Fin n → Bool) (is : List (Fin n))
    (h : ∀ i ∈ is, p i = true) : val (gate v is) ◇ val (code p) = val v := by
  induction is with
  | nil => exact Algebra.k_apply (val v) (val (code p))
  | cons i is ih =>
    rw [gate_step,probe_on p i (h i (.head _)),ih (fun j k => h j (.tail _ k))]
    exact Algebra.identity_apply _

theorem gate_off (v : Term) (p : Fin n → Bool) (is : List (Fin n))
    (h : ¬ ∀ i ∈ is, p i = true) : val (gate v is) ◇ val (code p) = ⊥ := by
  induction is with
  | nil => simp at h
  | cons i is ih =>
    rw [gate_step]
    by_cases k : p i = true
    · rw [probe_on p i k,ih (by simpa [k] using h)]
      exact Algebra.identity_apply (⊥ : Behavior)
    rw [probe_off p i k,bot_apply]

end Table

/-! ## Compiling monotone operations on selected answers -/

namespace Table
variable {n m : Nat}

abbrev Bits (n : Nat) := Fin n → Bool

def Included (p q : Bits n) : Prop := ∀ i, p i = true → q i = true

def guard (p : Bits n) (v : Term) :=
  gate v ((List.finRange n).filter p)

theorem guard_le (p q : Bits n) (v : Term) (z : Behavior) :
    val (guard p v) ◇ val (code q) ≤ z ↔ (Included p q → val v ≤ z) := by
  have h : (∀ i ∈ (List.finRange n).filter p, q i = true) ↔ Included p q := by
    simp [Included]
  unfold guard
  by_cases k : Included p q
  · rw [gate_on _ _ _ (h.mpr k)]
    simp [k]
  rw [gate_off _ _ _ (h.not.mpr k)]
  simp [k]

variable {α : Type} (p : α → Bits n) (v : α → Term)

/-- Compile a table of positive triggers. Only sample rows need to be listed. -/
def emit : List α → Term
  | [] => BOT
  | a :: as => merge (guard (p a) (v a)) (emit as)

theorem emit_le (as : List α) (q : Bits n) (z : Behavior) :
    val (emit p v as) ◇ val (code q) ≤ z ↔
      ∀ a ∈ as, Included (p a) q → val (v a) ≤ z := by
  induction as with
  | nil => simp [emit,denote_bottom,bot_apply]
  | cons a as ih => simp [emit,merge_value,sup_app,sup_le_iff,guard_le,ih]

def Preserves := ∀ a b, Included (p a) (p b) → val (v a) ≤ val (v b)

theorem emit_exact (h : Preserves p v) (as : List α) (a : α)
    (cover : ∃ b ∈ as, p b = p a) :
    val (emit p v as) ◇ val (code (p a)) = val (v a) := by
  apply le_antisymm
  · rw [emit_le]
    exact fun b _ k => h b a k
  obtain ⟨b,e,k⟩ := cover
  have j : Included (p a) (p b) := by rw [k]; exact fun _ => id
  exact (h a b j).trans ((emit_le p v as (p a) _).mp le_rfl b e
    (by rw [k]; exact fun _ => id))

end Table

/-! ## The exact finite selection criterion for new program operations -/

namespace Table
variable {n m : Nat}

variable {α : Type} (p : α → Bits n)

/-- One representative for each answer that actually occurs. -/
theorem representatives : ∃ as : List α, ∀ a, ∃ b ∈ as, p b = p a := by
  classical
  let : Fintype (Set.range p) := Fintype.ofFinite _
  let pick : Set.range p → α := fun r => Classical.choose r.property
  refine ⟨Finset.univ.toList.map pick,fun a => ?_⟩
  let r : Set.range p := ⟨p a,a,rfl⟩
  exact ⟨pick r,List.mem_map.mpr ⟨r,by simp,rfl⟩,Classical.choose_spec r.property⟩

theorem implements (v : α → Term) :
    (∃ f : Term, ∀ a, val f ◇ val (code (p a)) = val (v a)) ↔ Preserves p v := by
  constructor
  · rintro ⟨f,e⟩ a b h
    rw [← e,← e]
    exact app_mono le_rfl ((order _ _).mpr h)
  intro h
  obtain ⟨as,k⟩ := representatives p
  exact ⟨emit p v as,fun a => emit_exact p v h as a (k a)⟩

theorem transport (q : α → Bits m) :
    (∃ f : Term, ∀ a, val f ◇ val (code (p a)) = val (code (q a))) ↔
      ∀ a b, Included (p a) (p b) → Included (q a) (q b) := by
  rw [implements p (fun x => code (q x))]
  simp only [Preserves,order,Included]

/-- A new positive Horn observation needs exactly monotonicity on attainable answers. -/
theorem additional {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (P : α → Prop) :
    (∃ f : Term, ∀ a, Proves s (.nle (f ▹ code (p a)) BOT) ↔ P a) ↔
      ∀ a b, Included (p a) (p b) → P a → P b := by
  classical
  constructor
  · rintro ⟨f,e⟩ a b h k
    rw [← e,Head.exact i j] at k ⊢
    exact fun u => k (le_bot_iff.mp ((app_mono (le_refl (val f))
      ((order _ _).mpr h)).trans u.le))
  intro h
  let v : α → Term := fun a => if P a then .identity else BOT
  have hv : Preserves p v := by
    intro a b e
    by_cases k : P a
    · simp [v,k,h a b e k]
    simp [v,k,denote_bottom]
  obtain ⟨f,e⟩ := (implements p v).mpr hv
  refine ⟨f,fun a => ?_⟩
  rw [Head.exact i j]
  change val f ◇ val (code (p a)) ≠ ⊥ ↔ _
  rw [e]
  by_cases k : P a <;> simp [v,k,identity_ne_bot,denote_bottom]

end Table

end Hstar.KernelQuote
