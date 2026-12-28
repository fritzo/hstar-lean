module

import Hstar.Oracle.ChurchInduction
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.OrderTests

/-! # The powerset of natural numbers inside the principal ideal of V -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Church

open SystemF.Certificate (church run decode run_zero run_succ)
open PartrecCompiler (num)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "K" => embed (Algebra.denote Term.k)
local notation "V" => embed (Algebra.denote Term.closure)

def atom (n : ℕ) := embed (church n)

/-- A single argument path, so arbitrary joins distribute even at the empty family. -/
def path : ℕ → Completion → Completion
  | 0, x => app (app x TOP) BOT
  | n+1, x => path n (app (app x BOT) I)

theorem path_bot (n : ℕ) : path n BOT = BOT := by
  induction n with
  | zero => rw [path, bot_apply, bot_apply]
  | succ _ ih => rw [path, bot_apply, bot_apply, ih]

theorem path_num (n m : ℕ) : path n (embed (num m)) = if n = m then TOP else BOT := by
  have step (j : ℕ) (u v : Behavior) :
      app (app (embed (num (j+1))) (embed u)) (embed v) = app (embed v) (embed (num j)) := by
    simp only [app_embed, PartrecCompiler.num_succ_apply]
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => change app (app K TOP) BOT = _; simp only [k_apply, ite_true]
    | succ m => rw [path, step, bot_apply, ite_eq_right (Nat.zero_ne_add_one m)]
  | succ n ih =>
    cases m with
    | zero =>
      change path n (app (app K BOT) I) = _
      rw [k_apply, path_bot, ite_eq_right (Nat.succ_ne_zero n)]
    | succ m => simp only [path, step, identity_apply, ih, Nat.succ.injEq]

theorem path_mono (n : ℕ) : Monotone (path n) := by
  induction n with
  | zero => exact fun _ _ h => app_mono (app_mono h le_rfl) le_rfl
  | succ _ ih => exact fun _ _ h => ih (app_mono (app_mono h le_rfl) le_rfl)

theorem path_sup {ι : Type} (n : ℕ) (f : ι → Completion) :
    path n (⨆ i, f i) = ⨆ i, path n (f i) := by
  induction n generalizing f with
  | zero => simp only [path, iSup_app_left]
  | succ _ ih => simp only [path, iSup_app_left, ih]

def probe (n : ℕ) (c : Completion) := path n (app (app c R) K)

theorem probe_atom (n m : ℕ) : probe n (atom m) = if n = m then TOP else BOT := by
  have e : app (app (atom m) R) K = embed (num m) := by
    rw [atom, app_embed, app_embed]
    exact congrArg embed (decode m)
  rw [probe, e, path_num]

theorem atom_le (n : ℕ) : atom n ≤ V := by
  rw [← test_iff, induction_iff]
  intro f x hx
  induction n with
  | zero =>
    change app (app (embed (Behavior.app _ _)) f) x ≤ x
    rw [← app_embed, k_apply, identity_apply]
  | succ n ih =>
    have he (u v : Completion) :
        app (app (atom (n+1)) u) v = app u (app (app (atom n) u) v) := by
      unfold atom
      approximate_completion
      exact run_succ n _ _
    rw [he]
    exact (app_mono le_rfl ih).trans hx

def name (s : Set ℕ) := ⨆ n : s, atom n.val
def support (x : Completion) : Set ℕ := {n | atom n ≤ x}

theorem name_le (s : Set ℕ) : name s ≤ V := iSup_le fun n => atom_le n.val

theorem adjunction (s : Set ℕ) (x : Completion) : name s ≤ x ↔ s ⊆ support x := by
  rw [name, iSup_le_iff]
  exact ⟨fun h n hn => h ⟨n,hn⟩,fun h n => h n.property⟩

theorem member (n : ℕ) (s : Set ℕ) : atom n ≤ name s ↔ n ∈ s := by
  refine ⟨fun hn => ?_, fun h => le_iSup (fun m : s => atom m.val) ⟨n,h⟩⟩
  by_contra he
  have h := path_mono n (app_mono (app_mono hn (le_refl R)) (le_refl K))
  change probe n (atom n) ≤ probe n (name s) at h
  rw [probe_atom, ite_eq_left rfl] at h
  have hb : probe n (name s) ≤ BOT := by
    rw [probe, name, iSup_app_left, iSup_app_left, path_sup]
    apply iSup_le
    intro m
    change probe n (atom m.val) ≤ BOT
    rw [probe_atom, ite_eq_right (show n ≠ m.val from fun e => he (e.symm ▸ m.property))]
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) (h.trans hb)))

theorem support_name (s : Set ℕ) : support (name s) = s := Set.ext fun n => member n s

theorem inclusion (s t : Set ℕ) : name s ≤ name t ↔ s ⊆ t := by
  rw [adjunction, support_name]

theorem union (s t : Set ℕ) : name (s ∪ t) = name s ⊔ name t := by
  apply le_antisymm
  · rw [adjunction, Set.union_subset_iff]
    exact ⟨(adjunction _ _).mp le_sup_left, (adjunction _ _).mp le_sup_right⟩
  rw [sup_le_iff, inclusion, inclusion]
  exact ⟨Set.subset_union_left, Set.subset_union_right⟩

/-- Set quantifiers can range over unrestricted values, provided the body
depends only on membership. -/
theorem forall_support (p : Set ℕ → Prop) :
    (∀ x : Completion, p (support x)) ↔ ∀ s, p s :=
  ⟨fun h s => support_name s ▸ h (name s),fun h x => h (support x)⟩

theorem forall_below (p : Set ℕ → Prop) :
    (∀ x : Completion, x ≤ V → p (support x)) ↔ ∀ s, p s :=
  ⟨fun h s => support_name s ▸ h (name s) (name_le s),fun h x _ => h (support x)⟩

theorem comprehension (p : ℕ → Prop) :
    ∃ x : Completion, x ≤ V ∧ ∀ n, atom n ≤ x ↔ p n :=
  ⟨name {n | p n}, name_le _, fun n => member n _⟩

/-- Any number-theoretic predicate, including one defined using tests,
has a test with first projection on the left and a constant on the right. -/
def principalTest (x : Completion) : OrderTests.Test := ⟨K,app K (app K x)⟩

theorem principalTest_iff (x : Completion) (a b : Behavior) :
    (principalTest x).holds a b ↔ embed a ≤ x := by
  simp only [OrderTests.Test.holds, principalTest, OrderTests.read, k_apply]

theorem test_comprehension (p : ℕ → Prop) :
    ∃ x : Completion, x ≤ V ∧ ∀ n, (principalTest x).holds (church n) (church n) ↔ p n := by
  obtain ⟨x,hx,h⟩ := comprehension p
  exact ⟨x,hx,fun n => (principalTest_iff _ _ _).trans (h n)⟩

/-- Eliminate the name from a membership judgment by quantifying over
all upper bounds of the generators. -/
theorem envelope (p : ℕ → Prop) (m : ℕ) :
    (∀ x : Completion, (∀ n, p n → atom n ≤ x) → atom m ≤ x) ↔ p m := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := comprehension p
    exact (hx m).mp (h x fun n hn => (hx n).mpr hn)
  exact fun hm _ hx => hx m hm

/-- An additive observation of a name reduces to one inequality per member. -/
theorem image_le {f : Completion} (hf : Additive f) (s : Set ℕ) (x : Completion) :
    app f (name s) ≤ x ↔ ∀ n, n ∈ s → app f (atom n) ≤ x := by
  rw [name, hf.app_iSup, iSup_le_iff]
  exact ⟨fun h n hn => h ⟨n,hn⟩,fun h n => h _ n.property⟩

end Hstar.Observation.Completion.Church
