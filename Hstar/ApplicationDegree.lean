module

public import Hstar.TestableList
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Degree bounds under unrestricted application

The carrier can be syntax or a subalgebra of behaviors. Distinguish the
actual exponent bounding output length from an index into a hierarchy
of exponents. Only the latter can always be rescaled to grow by at most
one per application level.
-/

@[expose] public section

namespace Hstar.ApplicationDegree

variable {X : Type} (op : X → X → X) (d : X → Nat)

/-- The image of every bounded square of degrees has bounded degree. -/
def Bounded : Prop :=
  ∀ n, ∃ m, ∀ f x, d f ≤ n → d x ≤ n → d (op f x) ≤ m

/-- Two measures have the same bounded sets. -/
def Equivalent (a b : X → Nat) : Prop :=
  (∀ n, ∃ m, ∀ x, a x ≤ n → b x ≤ m) ∧
  (∀ n, ∃ m, ∀ x, b x ≤ n → a x ≤ m)

private theorem least_bound (a : Nat) (r : Nat → Nat) (h : ∃ n, a ≤ r n) :
    ∃ k, a ≤ r k ∧ ∀ n, a ≤ r n → k ≤ n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩

/-- A classification up to reindexing. No effectiveness assumption
is made on the bounds, or on the change of scale. -/
theorem bounded_iff_levels : Bounded op d ↔
    ∃ level : X → Nat, Equivalent d level ∧
      ∀ f x, level (op f x) ≤ max (level f) (level x) + 1 := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Classical.axiomOfChoice h
    let r : Nat → Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ v => max (v + 1) (b v))
    have step (n : Nat) : r n < r (n + 1) := Nat.le_max_left _ _
    have mono : Monotone r := (strictMono_nat_of_lt_succ step).monotone
    have cover (x : X) : ∃ n, d x ≤ r n :=
      ⟨d x, (strictMono_nat_of_lt_succ step).id_le _⟩
    have least (x : X) : ∃ k, d x ≤ r k ∧ ∀ n, d x ≤ r n → k ≤ n := by
      exact least_bound _ _ (cover x)
    obtain ⟨l, hl⟩ := Classical.axiomOfChoice least
    have spec (x : X) := (hl x).1
    refine ⟨l, ⟨fun n => ⟨n, fun x hx => (hl x).2 n
      (hx.trans ((strictMono_nat_of_lt_succ step).id_le _))⟩,
      fun n => ⟨r n, fun x hx => (spec x).trans (mono hx)⟩⟩, ?_⟩
    intro f x
    apply (hl _).2
    exact (hb _ f x ((spec f).trans (mono (le_max_left _ _)))
      ((spec x).trans (mono (le_max_right _ _)))).trans (Nat.le_max_right _ _)
  · rintro ⟨l, ⟨hl, hd⟩, hop⟩ n
    obtain ⟨k, hk⟩ := hl n
    obtain ⟨m, hm⟩ := hd (k + 1)
    exact ⟨m, fun f x hf hx => hm _ ((hop f x).trans
      (Nat.add_le_add_right (max_le (hk f hf) (hk x hx)) 1))⟩

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable
local notation "bits" => encodeList bool

variable (eval : X → Behavior)

/-- Fully read Scott output has polynomial length. This is necessary
for a cost bound that charges for the whole answer. -/
def OutputBound : Prop :=
  ∀ f, ∃ c : Nat, ∀ xs ys : List Bool, app (eval f) (bits xs) = bits ys →
    ys.length + 1 ≤ c * (xs.length + 1) ^ d f

/-- Exact growth on the shifted length, to make composition multiplicative. -/
def Power (f : X) (k : Nat) : Prop :=
  ∀ xs : List Bool, ∃ ys : List Bool, app (eval f) (bits xs) = bits ys ∧
    ys.length + 1 = (xs.length + 1) ^ k

variable {d eval}

theorem Power.le_degree {f : X} {k : Nat} (h : Power eval f k) (hd : OutputBound d eval) :
    k ≤ d f := by
  obtain ⟨c, hc⟩ := hd f
  obtain ⟨ys, he, hy⟩ := h (List.replicate c true)
  have hb := hc _ _ he
  rw [hy, List.length_replicate] at hb
  by_contra! lt
  have hlt : c * (c + 1) ^ d f < (c + 1) ^ (d f + 1) := by
    rw [pow_succ, Nat.mul_comm c]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
  exact (not_lt_of_ge hb) (hlt.trans_le (Nat.pow_le_pow_right (by omega) lt))

/-- A generating family is sufficient if every invariant of its leaves
preserved by application holds throughout the carrier. -/
def Generates (seed : X → Prop) : Prop :=
  ∀ p : X → Prop, (∀ x, seed x → p x) → (∀ f x, p f → p x → p (op f x)) → ∀ x, p x

variable {op}

/-- Every square of degrees above the generator bound must have an
application escaping that square. No monotonicity assumption is needed. -/
theorem escapes {seed : X → Prop} (gen : Generates op seed)
    (hd : OutputBound d eval) (complete : ∀ k, ∃ f, Power eval f k)
    (n : Nat) (hn : ∀ x, seed x → d x ≤ n) :
    ∃ f x, d f ≤ n ∧ d x ≤ n ∧ n < d (op f x) := by
  by_contra! h
  obtain ⟨f, hf⟩ := complete (n + 1)
  exact Nat.not_succ_le_self n ((hf.le_degree hd).trans (gen (fun x => d x ≤ n) hn h f))

/-- A monotone numerical application law must strictly increase on the
diagonal from the generator bound onward. -/
theorem diagonal {seed : X → Prop} (gen : Generates op seed)
    (hd : OutputBound d eval) (complete : ∀ k, ∃ f, Power eval f k)
    {law : Nat → Nat → Nat}
    (mono : ∀ a b c e, a ≤ c → b ≤ e → law a b ≤ law c e)
    (bound : ∀ f x, d (op f x) ≤ law (d f) (d x))
    (n : Nat) (hn : ∀ x, seed x → d x ≤ n) : n < law n n := by
  obtain ⟨f, x, hf, hx, h⟩ := escapes gen hd complete n hn
  exact h.trans_le ((bound f x).trans (mono _ _ _ _ hf hx))

/-- A fixed left operand that squares shifted output length cannot
increase the actual degree by only a bounded additive amount. -/
theorem unbounded_increment (hd : OutputBound d eval) {q : X}
    (square : Power eval q 2) {u : X}
    (hu : ∀ x z, app (eval (op u x)) z = app (eval q) (app (eval x) z))
    (c : Nat) : ∃ x, d x + c < d (op u x) := by
  by_contra! h
  have iter (n : Nat) : ∃ x k, Power eval x k ∧ 2 ^ (n + 1) = k ∧ d x ≤ d q + n * c := by
    induction n with
    | zero => exact ⟨q, 2, square, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨x, k, hx, hk, hdx⟩ := ih
      refine ⟨op u x, k * 2, ?_, by rw [pow_succ, hk], ?_⟩
      · intro xs
        obtain ⟨ys, hy, ey⟩ := hx xs
        obtain ⟨zs, hz, ez⟩ := square ys
        exact ⟨zs, by rw [hu, hy, hz], by rw [ez, ey, pow_mul]⟩
      · rw [Nat.succ_mul]
        have := h x
        omega
  have exp (n : Nat) : n * n ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      by_cases hn : n < 3
      · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        all_goals decide
      nlinarith
  obtain ⟨x, k, hx, hk, hdx⟩ := iter (d q + c + 1)
  have := (exp _).trans (hk.le.trans ((hx.le_degree hd).trans hdx))
  nlinarith

/-! ## Composition with explicit intermediate words -/

/-- A deterministic function on words with an associated cost. -/
structure Stage where
  run : List Bool → List Bool
  cost : List Bool → Nat

namespace Stage

/-- Charge both stages, with the first result materialized once. -/
def comp (f g : Stage) : Stage :=
  ⟨f.run ∘ g.run, fun xs => g.cost xs + f.cost (g.run xs)⟩

/-- One exponent bounds both time and the shifted output length. -/
def Bound (f : Stage) (k : Nat) : Prop :=
  ∃ c : Nat, ∀ xs, f.cost xs + ((f.run xs).length + 1) ≤ c * (xs.length + 1) ^ k

theorem Bound.comp {f g : Stage} {k l : Nat} (hf : f.Bound k) (hg : g.Bound l) (hk : 1 ≤ k) :
    (f.comp g).Bound (l * k) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨b + a * b ^ k, fun xs => ?_⟩
  change g.cost xs + f.cost (g.run xs) + ((f.run (g.run xs)).length + 1) ≤ _
  rw [Nat.add_assoc, Nat.add_mul]
  have hs := hb xs
  apply Nat.add_le_add
  · exact (Nat.le_add_right _ _).trans (hs.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right l hk))))
  · apply (ha (g.run xs)).trans
    rw [Nat.mul_assoc, pow_mul, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_add_left _ _).trans hs) _)

def Realizes (f : Stage) (t : Behavior) : Prop :=
  ∀ xs, app t (bits xs) = bits (f.run xs)

theorem Realizes.comp {f g : Stage} {t u : Behavior} (hf : f.Realizes t) (hg : g.Realizes u) :
    (f.comp g).Realizes (Algebra.comp t u) := by
  intro xs
  rw [Observation.Behavior.comp_apply, hg, hf]
  rfl

end Stage
end Hstar.ApplicationDegree
