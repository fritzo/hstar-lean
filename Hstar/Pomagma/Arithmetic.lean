module

public import Hstar.Pomagma.Family
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A classical calculus with unrestricted comprehension and set induction

A stack slot has three independent observations. Quantification uses the
whole slot. Comprehension samples its body at canonical number slots.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Arithmetic
open Observation
open Completion (app comp embed pair)
open Family (tag tag_eq binary binary_apply all_apply push push_apply lookup hd_pair tl_pair)
open PartrecCompiler (num natTest natTest_num)

local notation "H" => embed (SystemF.Certificate.val SystemF.Certificate.headT)
local notation "T" => embed (SystemF.Certificate.val SystemF.Certificate.tailT)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "P" => embed (Algebra.denote Term.pair)

structure Value where
  n : Nat
  members : Nat → Prop
  holds : Prop

def number (n : Nat) : Value := ⟨n, fun _ => False, False⟩
def truth (p : Prop) : Value := ⟨0, fun _ => False, p⟩

def operation (i : Nat) (x y : Value) : Value :=
  match i with
  | 0 => truth (x.holds → y.holds)
  | 1 => truth (x = y)
  | 2 => truth (y.members x.n)
  | 3 => number (x.n + 1)
  | 4 => number (x.n + y.n)
  | _ + 5 => number (x.n * y.n)

def quantify (f : Value → Value) : Value :=
  ⟨0, fun n => (f (number n)).holds, ∀ v, (f v).holds⟩

private theorem inj {i j : Nat} (h : num i = num j) : i = j := by
  by_contra hn
  have ht := congrArg (Behavior.app (natTest i)) h
  rw [natTest_num, natTest_num, ite_eq_left rfl, ite_eq_right hn] at ht
  exact Plotkin.idB_ne_bot ht

def bits (x : Value) : Nat → Prop
  | 0 => x.holds
  | i + 1 => x.members i

def graph (x : Value) : SystemF.Certificate.Rel :=
  fun _ v => ∃ i, v = num i ∧ bits x i

private theorem atom_inj {x y : Value}
    (h : Family.atom (graph x) = Family.atom (graph y)) (hn : x.n = y.n) : x = y := by
  have g := Family.Reads.unique (Family.Reads.atomR (graph x))
    (h.symm ▸ Family.Reads.atomR (graph y) : Family.Reads (Family.atom (graph x)) (graph y))
  have test (z : Value) (i : Nat) : graph z (num 0) (num i) ↔ bits z i := by
    refine ⟨?_, fun hi => ⟨i, rfl, hi⟩⟩
    rintro ⟨j, he, hj⟩
    exact inj he ▸ hj
  have b (i : Nat) : bits x i = bits y i := by
    apply propext
    rw [← test, ← test, g]
  have hs : x.members = y.members := funext fun i => b (i + 1)
  have hp : x.holds = y.holds := b 0
  cases x
  cases y
  congr

def atom (x : Value) := tag 0 (pair (embed (num x.n)) (Family.atom (graph x)))

inductive Reads : Completion → Value → Prop
  | param (v : Value) : Reads (atom v) v
  | zero : Reads (tag 2 K) (number 0)
  | op {x y a b} (i : Nat) : Reads x a → Reads y b →
      Reads (tag (i + 4) (pair x y)) (operation i a b)
  | bind {f : Completion} {b : Value → Value} :
      (∀ v, Reads (app f (atom v)) (b v)) → Reads (tag 3 f) (quantify b)

theorem Reads.unique {x a b} (h : Reads x a) (k : Reads x b) : a = b := by
  induction h generalizing b with
  | param v =>
    generalize he : atom v = z at k
    cases k <;> simp only [atom, tag_eq, Family.pair_eq,
      Nat.reduceEqDiff, false_and, true_and] at he
    exact atom_inj he.2 (inj (le_antisymm ((Completion.embed_le_iff _ _).mp he.1.le)
      ((Completion.embed_le_iff _ _).mp he.1.ge)))
  | zero =>
    generalize he : tag 2 K = z at k
    cases k <;> simp only [atom, tag_eq, Nat.reduceEqDiff, false_and] at he
    rfl
  | op i _ _ hl hr =>
    generalize he : tag (i + 4) _ = z at k
    cases k <;> simp only [atom, tag_eq, Nat.reduceEqDiff, false_and] at he
    obtain ⟨hi, he⟩ := he
    obtain rfl := hi
    obtain ⟨rfl, rfl⟩ := Family.pair_eq.mp he
    exact congrArg₂ (operation i) (hl (by assumption)) (hr (by assumption))
  | bind _ ih =>
    generalize he : tag 3 _ = z at k
    cases k with
    | bind hb =>
      obtain rfl := (tag_eq.mp he).2
      exact congrArg quantify (funext fun v => ih v (hb v))
    | _ => simp only [atom, tag_eq, Nat.reduceEqDiff, false_and] at he

abbrev Env := Nat → Value
abbrev Meaning := Env → Value

def Stack (e : Completion) (ρ : Env) := ∀ i, Reads (lookup e i) (ρ i)

def cons (r : Value) (ρ : Env) : Env
  | 0 => r
  | i + 1 => ρ i

theorem Stack.cons {e ρ x r} (h : Stack e ρ) (hx : Reads x r) :
    Stack (pair x e) (cons r ρ) := by
  rintro (_ | i)
  · rw [lookup, hd_pair]; exact hx
  rw [lookup, tl_pair]; exact h i

theorem Stack.tail {e ρ} (h : Stack e ρ) : Stack (app T e) (fun i => ρ (i + 1)) :=
  fun i => h (i + 1)

theorem stack_exists : ∃ e ρ, Stack e ρ := by
  let r : Value := number 0
  let f := app P (atom r)
  let e := app (embed (Algebra.denote Term.leastFixedPoint)) f
  have hy (g : Completion) : app (embed (Algebra.denote Term.leastFixedPoint)) g =
      app g (app (embed (Algebra.denote Term.leastFixedPoint)) g) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  have he : e = pair (atom r) e := hy f
  refine ⟨e, fun _ => r, fun i => ?_⟩
  induction i with
  | zero => rw [lookup, he, hd_pair]; exact .param _
  | succ i ih => rw [lookup, he, tl_pair]; exact ih

/-- The same family must work on every representation of a semantic environment. -/
def Rep (a : Completion) (A : Meaning) : Prop :=
  ∀ e ρ, Stack e ρ → Reads (app a e) (A ρ)

def Form (a : Completion) := ∃ A, Rep a A


def Valid (a : Completion) := ∀ e ρ, Stack e ρ → ∃ x, Reads (app a e) x ∧ x.holds

def zero := app K (tag 2 K)
def node (i : Nat) (a b : Completion) := app (app (embed (binary (i + 4))) a) b

variable {a b c : Completion} {A B C : Meaning}

theorem Rep.valid (h : Rep a A) : Valid a ↔ ∀ e ρ, Stack e ρ → (A ρ).holds := by
  constructor
  · intro ha e ρ he
    obtain ⟨x, hx, ht⟩ := ha e ρ he
    exact hx.unique (h e ρ he) ▸ ht
  exact fun ha e ρ he => ⟨_, h e ρ he, ha e ρ he⟩

theorem head : Rep H (fun ρ => ρ 0) := fun _ _ h => h 0

theorem z : Rep zero (fun _ => number 0) := by
  intro e ρ _
  rw [zero, Completion.k_apply]
  exact .zero

theorem consistent : ¬ Valid zero := by
  intro h
  obtain ⟨e, ρ, he⟩ := stack_exists
  exact z.valid.mp h e ρ he

theorem Rep.bin (ha : Rep a A) (i : Nat) (hb : Rep b B) :
    Rep (node i a b) (fun ρ => operation i (A ρ) (B ρ)) := by
  intro e ρ h
  rw [node, binary_apply]
  exact .op i (ha e ρ h) (hb e ρ h)

theorem Rep.all (hb : Rep b B) :
    Rep (Family.all b) (fun ρ => quantify (fun r => B (cons r ρ))) := by
  intro e ρ h
  rw [all_apply]
  apply Reads.bind
  intro r
  rw [Family.bind_apply]
  exact hb _ _ (h.cons (.param r))

theorem Rep.shift (ha : Rep a A) :
    Rep (comp a T) (fun ρ => A (fun i => ρ (i + 1))) := by
  intro e ρ h
  rw [Completion.comp_apply]
  exact ha _ _ h.tail

theorem Rep.inst (hb : Rep b B) (ha : Rep a A) :
    Rep (comp b (push a)) (fun ρ => B (cons (A ρ) ρ)) := by
  intro e ρ h
  rw [Completion.comp_apply, push_apply]
  exact hb _ _ (h.cons (ha _ _ h))


theorem form_head : Form H := ⟨_, head⟩
theorem form_zero : Form zero := ⟨_, z⟩
theorem form_all (ha : Form a) : Form (Family.all a) :=
  ha.elim fun _ h => ⟨_, h.all⟩
theorem form_shift (ha : Form a) : Form (comp a T) :=
  ha.elim fun _ h => ⟨_, h.shift⟩
theorem form_bin (i : Nat) (ha : Form a) (hb : Form b) : Form (node i a b) :=
  ha.elim fun _ h => hb.elim fun _ k => ⟨_, h.bin i k⟩

private theorem ext {x y : Completion} (h : ∀ z, app x z = app y z) : x = y :=
  le_antisymm (Completion.le_of_app_le fun z => (h z).le)
    (Completion.le_of_app_le fun z => (h z).ge)

theorem comp_zero (f : Completion) : comp zero f = zero := by
  apply ext
  intro e
  rw [Completion.comp_apply, zero, Completion.k_apply, Completion.k_apply]

theorem comp_node (i : Nat) (a b f : Completion) :
    comp (node i a b) f = node i (comp a f) (comp b f) := by
  apply ext
  intro e
  rw [Completion.comp_apply, node, node, binary_apply, binary_apply,
    Completion.comp_apply, Completion.comp_apply]

theorem mp (ha : Form a) (hb : Form b) (hp : Valid a) (hq : Valid (node 0 a b)) :
    Valid b := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact hb.valid.mpr fun e ρ h => (ha.bin 0 hb).valid.mp hq e ρ h (ha.valid.mp hp e ρ h)

theorem generalize (ha : Form a) (hp : Valid a) : Valid (Family.all a) := by
  obtain ⟨_, ha⟩ := ha
  exact ha.all.valid.mpr fun _ _ h v => ha.valid.mp hp _ _ (h.cons (.param v))

theorem zero_def :
    zero = app K (pair (app (embed (Algebra.denote .inr))
      (app (embed (Algebra.denote .inr)) K)) K) := by
  rw [Completion.app_embed, Completion.app_embed]
  rfl

theorem form_inst (ha : Form a) (hb : Form b) : Form (comp a (push b)) :=
  ha.elim fun _ h => hb.elim fun _ k => ⟨_, h.inst k⟩

theorem weak (ha : Form a) (hb : Form b) :
    Valid (node 0 a (node 0 b a)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply (ha.bin 0 (hb.bin 0 ha)).valid.mpr
  intro e ρ _
  exact fun x _ => x

theorem dist (ha : Form a) (hb : Form b) (hc : Form c) :
    Valid (node 0 (node 0 a (node 0 b c)) (node 0 (node 0 a b) (node 0 a c))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  apply ((ha.bin 0 (hb.bin 0 hc)).bin 0 ((ha.bin 0 hb).bin 0 (ha.bin 0 hc))).valid.mpr
  intro e ρ _
  exact fun f g x => f x (g x)

theorem classical (ha : Form a) :
    Valid (node 0 (node 0 (node 0 a zero) zero) a) := by
  obtain ⟨A, ha⟩ := ha
  apply (((ha.bin 0 z).bin 0 z).bin 0 ha).valid.mpr
  intro e ρ _
  exact Classical.byContradiction

theorem spec (ha : Form a) (hb : Form b) :
    Valid (node 0 (Family.all a) (comp a (push b))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply (ha.all.bin 0 (ha.inst hb)).valid.mpr
  intro e ρ _
  exact fun p => p (B ρ)

theorem vac (ha : Form a) :
    Valid (node 0 a (Family.all (comp a T))) := by
  obtain ⟨A, ha⟩ := ha
  apply (ha.bin 0 ha.shift.all).valid.mpr
  intro e ρ _
  exact fun p _ => p

theorem map_all (ha : Form a) (hb : Form b) :
    Valid (node 0 (Family.all (node 0 a b)) (node 0 (Family.all a) (Family.all b))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 0 hb).all.bin 0 (ha.all.bin 0 hb.all)).valid.mpr
  intro e ρ _
  exact fun f g v => f v (g v)

theorem refl (ha : Form a) :
    Valid (node 1 a a) := by
  obtain ⟨A, ha⟩ := ha
  apply (ha.bin 1 ha).valid.mpr
  intro e ρ _
  rfl

theorem subst_eq (ha : Form a) (hb : Form b) (hc : Form c) :
    Valid (node 0 (node 1 a b) (node 0 (comp c (push a)) (comp c (push b)))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨C, hc⟩ := hc
  apply ((ha.bin 1 hb).bin 0 ((hc.inst ha).bin 0 (hc.inst hb))).valid.mpr
  intro e ρ _
  change A ρ = B ρ → (C (cons (A ρ) ρ)).holds → (C (cons (B ρ) ρ)).holds
  intro he
  rw [he]
  exact id

theorem succ_num (ha : Form a) :
    Valid (node 1 (node 3 a a) (node 4 (node 3 a a) zero)) := by
  obtain ⟨A, ha⟩ := ha
  apply ((ha.bin 3 ha).bin 1 ((ha.bin 3 ha).bin 4 z)).valid.mpr
  intro e ρ _
  rfl

theorem add_num (ha : Form a) (hb : Form b) :
    Valid (node 1 (node 4 a b) (node 4 (node 4 a b) zero)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 4 hb).bin 1 ((ha.bin 4 hb).bin 4 z)).valid.mpr
  intro e ρ _
  rfl

theorem mul_num (ha : Form a) (hb : Form b) :
    Valid (node 1 (node 5 a b) (node 4 (node 5 a b) zero)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 5 hb).bin 1 ((ha.bin 5 hb).bin 4 z)).valid.mpr
  intro e ρ _
  rfl

theorem succ_ne (ha : Form a) :
    Valid (node 0 (node 1 (node 3 a a) zero) zero) := by
  obtain ⟨A, ha⟩ := ha
  apply (((ha.bin 3 ha).bin 1 z).bin 0 z).valid.mpr
  intro e ρ _
  exact fun h => Nat.succ_ne_zero _ (congrArg Value.n h)

theorem succ_inj (ha : Form a) (hb : Form b) :
    Valid (node 0 (node 1 a (node 4 a zero))
      (node 0 (node 1 b (node 4 b zero))
        (node 0 (node 1 (node 3 a a) (node 3 b b)) (node 1 a b)))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 1 (ha.bin 4 z)).bin 0
    ((hb.bin 1 (hb.bin 4 z)).bin 0
      (((ha.bin 3 ha).bin 1 (hb.bin 3 hb)).bin 0 (ha.bin 1 hb)))).valid.mpr
  intro e ρ _ ha hb he
  have hn := Nat.succ.inj (congrArg Value.n he)
  exact ha.trans ((congrArg number hn).trans hb.symm)

theorem add_succ (ha : Form a) (hb : Form b) :
    Valid (node 1 (node 4 a (node 3 b b)) (node 3 (node 4 a b) (node 4 a b))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 4 (hb.bin 3 hb)).bin 1 ((ha.bin 4 hb).bin 3 (ha.bin 4 hb))).valid.mpr
  intro e ρ _
  rfl

theorem mul_zero (ha : Form a) :
    Valid (node 1 (node 5 a zero) zero) := by
  obtain ⟨A, ha⟩ := ha
  apply ((ha.bin 5 z).bin 1 z).valid.mpr
  intro e ρ _
  rfl

theorem mul_succ (ha : Form a) (hb : Form b) :
    Valid (node 1 (node 5 a (node 3 b b)) (node 4 (node 5 a b) a)) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 5 (hb.bin 3 hb)).bin 1 ((ha.bin 5 hb).bin 4 ha)).valid.mpr
  intro e ρ _
  rfl

theorem collect_in (ha : Form a) (hb : Form b) :
    Valid (node 0 (node 1 a (node 4 a zero)) (node 0 (comp b (push a)) (node 2 a (Family.all b)))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 1 (ha.bin 4 z)).bin 0 ((hb.inst ha).bin 0 (ha.bin 2 hb.all))).valid.mpr
  intro e ρ _
  change A ρ = number (A ρ).n → (B (cons (A ρ) ρ)).holds → _
  intro he hp
  exact (congrArg (fun v => (B (cons v ρ)).holds) he).mp hp

theorem collect_out (ha : Form a) (hb : Form b) :
    Valid (node 0 (node 1 a (node 4 a zero)) (node 0 (node 2 a (Family.all b)) (comp b (push a)))) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply ((ha.bin 1 (ha.bin 4 z)).bin 0 ((ha.bin 2 hb.all).bin 0 (hb.inst ha))).valid.mpr
  intro e ρ _
  change A ρ = number (A ρ).n → _ → (B (cons (A ρ) ρ)).holds
  intro he hp
  exact (congrArg (fun v => (B (cons v ρ)).holds) he).mpr hp

theorem induction (ha : Form a) :
    Valid (node 0 (node 2 zero a)
      (node 0 (Family.all (node 0 (node 1 H (node 4 H zero))
        (node 0 (node 2 H (comp a T)) (node 2 (node 3 H H) (comp a T)))))
        (Family.all (node 0 (node 1 H (node 4 H zero)) (node 2 H (comp a T)))))) := by
  obtain ⟨A, ha⟩ := ha
  have hn := head.bin 1 (head.bin 4 z)
  have hm := head.bin 2 ha.shift
  have hs := (head.bin 3 head).bin 2 ha.shift
  apply ((z.bin 2 ha).bin 0 ((hn.bin 0 (hm.bin 0 hs)).all.bin 0 (hn.bin 0 hm).all)).valid.mpr
  intro e ρ _ base step v _
  suffices ∀ n, (A ρ).members n from this v.n
  intro n
  induction n with
  | zero => exact base
  | succ n ih => exact step (number n) rfl ih

theorem zero_num : Valid (node 1 zero (node 4 zero zero)) :=
  (z.bin 1 (z.bin 4 z)).valid.mpr fun _ _ _ => rfl

end Hstar.Pomagma.Arithmetic
