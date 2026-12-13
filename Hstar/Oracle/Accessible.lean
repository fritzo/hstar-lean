module

public import Hstar.Oracle.Cuts
public import Hstar.A.CompletedPairs
public import Hstar.Oracle.Strength
import Hstar.Oracle.Coupled
import Hstar.Oracle.HyperarithmeticalSupport

/-! # The accessible part of a synchronized orbit -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num numTerm encodeTerm denote_numTerm primrec_encodeNum)
open Hstar.Plotkin (idB idB_ne_bot)
open Cuts

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB

/-- Two independent dynamics, started and advanced together.
The edge test receives a parent and a candidate child. -/
structure Dynamics where
  start : Behavior
  finish : Behavior
  advance : Behavior
  retreat : Behavior
  edge : Behavior

namespace Dynamics

def step (d : Dynamics) (z : Completion × Completion) : Completion × Completion :=
  (app (embed d.advance) z.1, app (embed d.retreat) z.2)

def orbit (d : Dynamics) : Set (Completion × Completion) :=
  Set.range fun n : ℕ => d.step^[n] (embed d.start, embed d.finish)

def child (d : Dynamics) (y x : Completion × Completion) : Prop :=
  y ∈ d.orbit ∧ app (app (embed d.edge) (pair x.1 x.2)) (pair y.1 y.2) ≠ BOT

/-- All and only the accessible vertices contribute their paired fields. -/
def accessible (d : Dynamics) : Completion :=
  ⨆ x ∈ d.orbit, ⨆ (_ : Acc d.child x), pair x.1 x.2

def opposed (d : Dynamics) : Prop :=
  d.start ≤ ap d.advance d.start ∧ ap d.retreat d.finish ≤ d.finish

end Dynamics

namespace Cuts

def point (n : ℕ) : Completion × Completion := (embed (lower n), embed (upper n))

def liftEdge (e : Behavior) : Behavior :=
  lam2 (cst e ⋆ (v1 ⋆ cst readCut) ⋆ (v0 ⋆ cst readCut) ⋆ cst idB ⋆ cst ⊥)

def system (e : Behavior) : Dynamics :=
  ⟨lower 0, upper 0, ap push idB, ap push ⊥, liftEdge e⟩

theorem system_opposed (e : Behavior) : (system e).opposed := by
  have hl := lower_mono (Nat.zero_le 1)
  have hu := upper_anti (Nat.zero_le 1)
  unfold lower at hl
  unfold upper at hu
  rw [Function.iterate_succ_apply' _ 1] at hl
  rw [Function.iterate_succ_apply' _ 0] at hu
  exact ⟨hl, hu⟩

theorem orbit_eq (e : Behavior) : (system e).orbit = Set.range point := by
  unfold Dynamics.orbit
  congr 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Dynamics.step, system, point, lower, upper, app_embed]
    rw [Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n
      (Behavior.fixed (ap push idB))]

private theorem read_pair (n : ℕ) :
    ap (Algebra.pair (lower n) (upper n)) readCut = num n := by
  rw [Behavior.pair_apply, readCut_apply]

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem child_iff (he : Trees.ComputesChild e r) (i n : ℕ) :
    (system e).child (point i) (point n) ↔ r i n := by
  have h (x y : Behavior) : ap (ap (liftEdge e) x) y =
      ap (ap (ap (ap e (ap x readCut)) (ap y readCut)) idB) ⊥ := by
    unfold liftEdge
    beta
  rw [Dynamics.child, orbit_eq, and_iff_right (Set.mem_range_self i)]
  simp only [point, pair, app_embed]
  change embed (ap (ap (liftEdge e) (Algebra.pair (lower n) (upper n)))
    (Algebra.pair (lower i) (upper i))) ≠ BOT ↔ _
  rw [h, read_pair, read_pair, he]
  split
  next hr =>
    rw [Behavior.k_apply]
    exact iff_of_true (fun hh => idB_ne_bot (embedding.injective hh)) hr
  next hr => rw [Behavior.falseSelector_apply]; simp [hr]

theorem acc_iff (he : Trees.ComputesChild e r) (n : ℕ) :
    Acc (system e).child (point n) ↔ Acc r n := by
  constructor
  · intro h
    generalize hx : point n = x at h
    induction h generalizing n with
    | intro x _ ih =>
      subst x
      exact Acc.intro n fun i hi => ih _ ((child_iff he i n).mpr hi) i rfl
  · intro h
    induction h with
    | intro n _ ih =>
      apply Acc.intro
      intro y hy
      have hm := hy.1
      rw [orbit_eq] at hm
      obtain ⟨i, rfl⟩ := hm
      exact ih i ((child_iff he i n).mp hy)

def probe : Behavior := lam3 (cst Hstar.PartrecCompiler.eqC ⋆ v2 ⋆
  (cst readCut ⋆ v1 ⋆ v0))

private theorem probe_eq (i n : ℕ) :
    app (pair (point n).1 (point n).2) (embed (ap probe (num i))) =
      if i = n then I else BOT := by
  have h (x p q : Behavior) : ap (ap (ap probe x) p) q =
      ap (ap Hstar.PartrecCompiler.eqC x) (ap (ap readCut p) q) := by
    unfold probe
    beta
  simp only [point, pair, app_embed]
  change embed (ap (Algebra.pair (lower n) (upper n)) _) = _
  rw [Behavior.pair_apply, h, readCut_apply, Hstar.PartrecCompiler.eq_num]
  split <;> rfl

open Classical in
theorem observe (he : Trees.ComputesChild e r) (i : ℕ) :
    app (system e).accessible (embed (ap probe (num i))) =
      if Acc r i then I else BOT := by
  rw [Dynamics.accessible, iSup_app_embed]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [iSup_app_embed]
    refine iSup_le fun hx => ?_
    rw [orbit_eq] at hx
    obtain ⟨n, rfl⟩ := hx
    rw [iSup_app_embed]
    refine iSup_le fun h => ?_
    rw [probe_eq]
    split
    next hi => subst i; rw [ite_eq_left ((acc_iff he n).mp h)]
    next => exact embed_bot_le _
  · split
    next hi =>
      refine le_iSup_of_le (point i) ?_
      rw [iSup_app_embed]
      refine le_iSup_of_le (by rw [orbit_eq]; exact Set.mem_range_self i) ?_
      rw [iSup_app_embed]
      refine le_iSup_of_le ((acc_iff he i).mpr hi) ?_
      rw [probe_eq, ite_eq_left rfl]
    next => exact embed_bot_le _

end Cuts

/-- A fixed pure consumer and a primitive recursive choice of its argument. -/
def Detects (x : Completion) (p : ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, app x (embed (ap probe (num (f n)))) ≠ BOT ↔ p n

theorem Detects.hyper {b : Behavior} {p : ℕ → Prop} (h : Detects (embed b) p) :
    Hyperarithmetical p := by
  obtain ⟨f, hf, he⟩ := h
  let t (n : ℕ) := Term.app (termOf b) (.app (termOf probe) (numTerm (f n)))
  have ht : Primrec fun n => encodeTerm (t n) :=
    primrec_appIndex.comp (Primrec.const _) (primrec_appIndex.comp
      (Primrec.const _) (primrec_encodeNum.comp hf))
  have hp : Arithmetical fun _ n => p n := by
    apply (convergence_arith ht).congr
    intro x n
    rw [← Hstar.PartrecCompiler.converges_iff_found, Behavior.converges_iff_ne_bot,
      ← Behavior.denote_eq, ← he, app_embed]
    change ap (Algebra.denote (termOf b)) (ap (Algebra.denote (termOf probe))
      (Algebra.denote (numTerm (f n)))) ≠ ⊥ ↔ _
    rw [denote_termOf, denote_termOf, denote_numTerm]
    exact not_congr (embedding.injective.eq_iff.symm)
  exact ⟨hp.allSequences.congr fun _ => by simp, hp.neg.allSequences.congr fun _ => by simp⟩

/-- One pair of opposed chains and one pure edge test suffice for every
lightface coanalytic predicate. Neither field alone can isolate a stage. -/
theorem accessible_hard :
    ∃ d : Dynamics, d.opposed ∧ (∀ p : ℕ → Prop, Coanalytic p → Detects d.accessible p) ∧
      ∀ b : Behavior, d.accessible ≠ embed b := by
  obtain ⟨edge, root, hedge, hroot, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
  have hard (p : ℕ → Prop) (hp : Coanalytic p) : Detects (system e).accessible p := by
    obtain ⟨f, hf, h⟩ := coanalytic_reduces_to_tableIndex hp
    refine ⟨root ∘ f, hroot.comp hf, fun n => ?_⟩
    rw [← h, ha, Function.comp_apply, observe he]
    split
    next ht => exact iff_of_true (fun hh => idB_ne_bot (embedding.injective hh)) ht
    next ht => simp [ht]
  refine ⟨system e, system_opposed e, hard, fun b hb => ?_⟩
  have h := hard _ tableIndex_coanalytic
  rw [hb] at h
  exact tableIndex_not_hyperarithmetical h.hyper

end Hstar.Observation.Completion
