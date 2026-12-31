module

public import Hstar.Oracle.Transfer
import Hstar.ArityJoin

/-! # Delayed probes of a callback

A finite delay after the original arguments permits inserting a large
summand in the probe without affecting the observed answer. Such large
summands exhaust the greatest input.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Behavior
namespace Argument
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "K" => raise
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => Algebra.comp
variable {f g h k p : Behavior} {m n : ℕ}
open Hstar.Quoting (bots)

def delay (n : ℕ) := (app K)^[n]

theorem delayed (n : ℕ) (x : Behavior) (ys : List Behavior) (e : ys.length = n) :
    applyList (delay n x) ys = x := by
  unfold delay
  simpa only [e, Nat.sub_self, Function.iterate_zero_apply] using
    raise_iterate_applyList_partial n x ys e.le

theorem delay_step (n : ℕ) (x : Behavior) : delay (n+1) x = K ⋅ delay n x :=
  Function.iterate_succ_apply' ..

theorem delay_mono (n : ℕ) : Monotone (delay n) :=
  Monotone.iterate (fun _ _ h => app_mono (le_refl K) h) n

def blanket (m k : ℕ) := delay m (TopChain.chain k)

def probe (m k : ℕ) := K ⋅ blanket m k

theorem masks (ys : List Behavior) (k : ℕ) :
    applyList (blanket ys.length k) (ys ++ List.replicate (k+1) BOT) = BOT := by
  rw [applyList_append,blanket,delayed _ _ _ rfl]
  have e (x : Behavior) (n : ℕ) : applyList x (List.replicate n BOT) = bots x n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,applyList,bots,ih]
  rw [e]
  exact TopChain.bots_chain k 0

theorem probe_all (m : ℕ) {z : Completion} (k : ∀ j, Completion.embed (f ⋅ probe m j) ≤ z)
    (p : Behavior) : Completion.embed (f ⋅ p) ≤ z := by
  have u (m : ℕ) : ⨆ j, Completion.embed (blanket m j) = Completion.embed TOP := by
    induction m with
    | zero => exact TopChain.iSup_embed_chain
    | succ m ih =>
      apply le_antisymm (iSup_le fun _ => (Completion.embed_le_iff ..).mpr _root_.le_top)
      have d : Directed (· ≤ ·) (blanket m) :=
        ((delay_mono m).comp TopChain.monotone_chain).directed_le
      have e := Completion.embed_app_le_iSup d K ih.ge
      have a : K ⋅ TOP = TOP := by apply ext; intro x; rw [top_apply]; exact k_apply ..
      rw [a] at e
      simpa only [blanket,delay_step] using e
  have d : Directed (· ≤ ·) (blanket (m+1)) :=
    ((delay_mono (m+1)).comp TopChain.monotone_chain).directed_le
  have e := Completion.embed_app_le_iSup d f (y := p)
    (by rw [u]; exact (Completion.embed_le_iff ..).mpr _root_.le_top)
  refine e.trans (iSup_le fun j => ?_)
  rw [blanket,delay_step]
  exact k j

def postpone (m n : ℕ) : Behavior → Behavior :=
  fun y => (app B)^[m] ((app (B ⋅ K))^[n] I) ⋅ y

theorem pad (n : ℕ) (x : Behavior) :
    ((app (B ⋅ K))^[n] I) ⋅ x = delay n x := by
  induction n with
  | zero => exact identity_apply _
  | succ n ih =>
    rw [Function.iterate_succ_apply',delay_step,← ih]
    exact comp_apply K ((app (B ⋅ K))^[n] I) x

theorem postponed (n : ℕ) (y : Behavior) (xs : List Behavior) :
    applyList (postpone xs.length n y) xs = delay n (applyList y xs) := by
  induction xs generalizing y with
  | nil => exact pad ..
  | cons x xs ih =>
    rw [applyList,applyList,postpone,List.length_cons,Function.iterate_succ_apply']
    exact (congrArg (fun w => applyList w xs) (comp_apply _ _ _)).trans (ih _)

end Argument
end Hstar.Observation.Behavior
