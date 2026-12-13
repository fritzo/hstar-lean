module

public import Hstar.Oracle.Cuts
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Transfer
public import Hstar.Oracle.CompletedApplication

/-! # Totality by external equality at a limit -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.LimitTest

open Hstar.ClosedLambda
open Hstar.PartrecCompiler (num recC rec_zero rec_succ)
open Hstar.QLess.Trees (rows embed_rows_le)
open Hstar.Plotkin (idB id_app idB_ne_bot)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB

def first : Behavior := lam2 (v1 ⋆ cst ⊥)
def shift : Behavior := lam3 (v2 ⋆ (v1 ⋆ v0))

def erase (n : ℕ) := (ap shift)^[n] first

theorem erase_zero (f x : Behavior) : ap (ap (erase 0) f) x = ap f ⊥ := by
  change ap (ap first f) x = _
  unfold first
  beta

theorem erase_succ (n : ℕ) (f x : Behavior) :
    ap (ap (erase (n + 1)) f) x = ap (erase n) (ap f x) := by
  rw [erase, Function.iterate_succ_apply']
  unfold shift erase
  beta

theorem erase_le (n : ℕ) (f : Behavior) : ap (erase n) f ≤ f := by
  induction n generalizing f with
  | zero =>
    apply Algebra.le_of_app_le
    intro x
    exact (erase_zero f x).trans_le (Behavior.app_mono le_rfl _root_.bot_le)
  | succ n ih =>
    apply Algebra.le_of_app_le
    intro x
    exact (erase_succ n f x).trans_le (ih _)

private theorem nil (t : Code) (n : ℕ) (h : Succeeds t (List.replicate n .top)) :
    [] ∈ (ap (erase n) (Behavior.ofCode t)).traces := by
  induction n generalizing t with
  | zero =>
    have he := equiv_top_of_all_stacks (t := t) (fun args => by simpa using h.append args)
    have ht : Behavior.ofCode t = Top.top := le_antisymm _root_.le_top he.2
    rw [Behavior.nil_mem_traces_iff, erase_zero, ht, Behavior.top_apply]
    exact Behavior.nil_mem_traces_top
  | succ n ih =>
    rw [List.replicate_succ] at h
    rw [Behavior.nil_mem_traces_iff, erase_succ]
    exact ih (.app t .top) (.app h)

private theorem cover (f : Behavior) (args : List Code) (h : args ∈ f.traces) :
    ∃ n, args ∈ (ap (erase n) f).traces := by
  induction args generalizing f with
  | nil =>
    induction f using Quotient.inductionOn with | h t
    obtain ⟨n, hn⟩ := Probe.converges (show Probe t [] from h)
    exact ⟨n, nil t n hn⟩
  | cons x xs ih =>
    rw [← Behavior.mem_traces_app] at h
    obtain ⟨n, hn⟩ := ih _ h
    exact ⟨n + 1, by rwa [← Behavior.mem_traces_app, erase_succ]⟩

theorem erase_sup : (⨆ n, embed (erase n)) = I := by
  apply le_antisymm
  · refine iSup_le fun n => (embed_le_iff _ _).mpr (Algebra.le_of_app_le fun f => ?_)
    exact (erase_le n f).trans_eq (id_app _).symm
  · apply le_of_app_le
    intro x
    rw [identity_apply]
    refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
    intro args h
    obtain ⟨n, hn⟩ := cover b.val args h
    exact embed_app_le (le_iSup (fun j => embed (erase j)) n) b.property hn

private def run (x : Completion) (n : ℕ) : Completion :=
  (fun z => app z I)^[n] x

private theorem run_iSup (x : ℕ → Completion) (n : ℕ) :
    run (⨆ i, x i) n = ⨆ i, run (x i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (z : Completion) : run z (n + 1) = app (run z n) I :=
      Function.iterate_succ_apply' _ _ _
    simp only [h, ih, iSup_app_embed]

private theorem run_bot (n : ℕ) : run BOT n = BOT := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (Function.iterate_succ_apply' (fun z => app z I) n BOT).trans
      ((congrArg (app · I) ih).trans (bot_apply _))

private theorem run_erase (n m : ℕ) (h : n ≤ m) :
    run (embed (erase n)) (m + 2) = BOT := by
  have hz (i : ℕ) (hi : i ≤ m) : run (embed (ap (erase i) idB)) (m + 1) = BOT := by
    clear h
    induction i generalizing m with
    | zero =>
      rw [run, Function.iterate_succ_apply, app_embed, erase_zero, id_app]
      exact run_bot _
    | succ i ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [run, Function.iterate_succ_apply, app_embed, erase_succ, id_app]
        exact ih m (by omega)
  rw [run, Function.iterate_succ_apply, app_embed]
  exact hz n h

def checkStep : Behavior := lam3 ((v2 ⋆ v1) ⋆ v0)

def checkPrefix (f : Completion) (n : ℕ) : Completion :=
  app (app (app (embed recC) I) (app (embed checkStep) f)) (embed (num n))

theorem check_zero (f : Completion) : checkPrefix f 0 = I := by
  unfold checkPrefix
  approximate_completion
  exact rec_zero _ _

theorem check_succ (f : Completion) (n : ℕ) :
    checkPrefix f (n + 1) = app (app f (embed (num n))) (checkPrefix f n) := by
  unfold checkPrefix
  approximate_completion
  rw [rec_succ]
  have h (g x y : Behavior) : ap (ap (ap checkStep g) x) y = ap (ap g x) y := by
    unfold checkStep
    beta
  rw [h]

def stage : Behavior := lam2 ((cst recC ⋆ cst idB ⋆ (cst checkStep ⋆ v1) ⋆ v0) ⋆
  (cst (Cuts.iterateC shift first) ⋆ v0))

theorem stage_apply (f : Completion) (n : ℕ) :
    app (app (embed stage) f) (embed (num n)) = app (checkPrefix f n) (embed (erase n)) := by
  have h (g x : Behavior) : ap (ap stage g) x =
      ap (ap (ap (ap recC idB) (ap checkStep g)) x) (ap (Cuts.iterateC shift first) x) := by
    unfold stage
    beta
  unfold checkPrefix
  approximate_completion
  rw [h, Cuts.iterateC_num]
  rfl

def test : Behavior := lam2 (cst rows ⋆ (cst stage ⋆ (v1 ⋆ v0)))

theorem test_eq (e c : Completion) :
    app (app (embed test) e) c =
      ⨆ n, app (checkPrefix (app e c) n) (embed (erase n)) := by
  have h : app (app (embed test) e) c =
      app (embed rows) (app (embed stage) (app e c)) := by
    approximate_completion
    unfold test
    beta
  have hr (x : Completion) : app (embed rows) x = ⨆ n, app x (embed (num n)) := by
    apply le_antisymm
    · rw [app_right]
      exact iSup_le fun b => (embed_rows_le _ _).mpr fun i =>
        le_iSup_of_le i (embed_app_le b.property le_rfl)
    · refine iSup_le fun i => ?_
      rw [app_left]
      exact iSup_le fun b => (embed_rows_le b.val _).mp (embed_app_le le_rfl b.property) i
  rw [h, hr]
  exact iSup_congr fun n => stage_apply _ n

private theorem check_eq (f : Completion) (hf : ∀ i, app f (embed (num i)) = I ∨
    app f (embed (num i)) = BOT) (n : ℕ) :
    (∀ i < n, app f (embed (num i)) = I) ∧ checkPrefix f n = I ∨ checkPrefix f n = BOT := by
  induction n with
  | zero => exact .inl ⟨by simp, check_zero _⟩
  | succ n ih =>
    rw [check_succ]
    rcases hf n with h | h
    · rw [h, identity_apply]
      rcases ih with ⟨hp, hi⟩ | hb
      · refine .inl ⟨fun i hl => ?_, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
        · exact hp i hlt
        · exact h
      · exact .inr hb
    · exact .inr (by rw [h, bot_apply])

/-- External equality to I recognizes totality on binary rows. The
result is allowed to be a proper approximation of I on failure. -/
theorem test_eq_identity_iff (e c : Completion)
    (hf : ∀ i, app (app e c) (embed (num i)) = I ∨ app (app e c) (embed (num i)) = BOT) :
    app (app (embed test) e) c = I ↔ ∀ i, app (app e c) (embed (num i)) = I := by
  rw [test_eq]
  constructor
  · intro h m
    by_contra hm
    have hi : run I (m + 2) = I := by
      generalize m + 2 = n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [run, Function.iterate_succ_apply, identity_apply]
        exact ih
    have hh := congrArg (fun z => run z (m + 2)) h
    rw [run_iSup, hi] at hh
    have hb : I ≤ BOT := by
      refine hh.ge.trans (iSup_le fun n => ?_)
      rcases check_eq _ hf n with ⟨hp, he⟩ | he
      · have hn : n ≤ m := le_of_not_gt fun hlt => hm (hp m hlt)
        rw [he, identity_apply, run_erase n m hn]
      · rw [he, bot_apply, run_bot]
    exact idB_ne_bot (le_antisymm ((embed_le_iff _ _).mp hb) _root_.bot_le)
  · intro ht
    have hc (n : ℕ) : checkPrefix (app e c) n = I := by
      induction n with
      | zero => exact check_zero _
      | succ n ih => rw [check_succ, ht, identity_apply, ih]
    simp only [hc, identity_apply, erase_sup]

/-- A different relaxation uses the error value for convergence. -/
def divergence : Behavior :=
  lam2 (cst (Algebra.denote .j) ⋆ cst idB ⋆ (cst Behavior.div ⋆ (v1 ⋆ v0)))

open Classical in
theorem divergence_apply (e c : Completion) :
    app (app (embed divergence) e) c =
      if app e c = BOT then I else embed (Top.top : Behavior) := by
  have h : app (app (embed divergence) e) c = I ⊔ app (embed Behavior.div) (app e c) := by
    approximate_completion
    unfold divergence
    simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    rfl
  rw [h]
  split
  next hb =>
    rw [hb, app_embed, Behavior.div_bot]
    exact sup_eq_left.mpr (embed_bot_le _)
  next hn =>
    apply le_antisymm (le_embed_top _)
    apply le_sup_of_le_right
    by_contra ht
    apply hn
    apply le_antisymm _ (embed_bot_le _)
    refine (iSup_embed_below _).ge.trans (iSup_le fun b => ?_)
    rcases Behavior.div_range_rule b.val with hb | hb
    · exact (ht (hb ▸ (embed_app_le (le_refl (embed Behavior.div)) b.property) :
        embed (Top.top : Behavior) ≤ _)).elim
    · rw [hb]

end Hstar.Observation.Completion.LimitTest
