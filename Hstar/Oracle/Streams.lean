module

public import Hstar.Oracle.Cuts
public import Hstar.Oracle.Compact
import Hstar.Oracle.Semantic
import Hstar.Oracle.Coupled

/-! # Boolean streams and finite Scott tables -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Streams

open Hstar.ClosedLambda
open Hstar.PartrecCompiler (num num_succ_apply)
open Behavior (box box_apply bot_apply fixed fixed_unfold k_apply)
open Cuts (push push_apply)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

def bit (b : Bool) : Behavior := if b then K else Behavior.falseSelector

def initial (a : ℕ → Bool) : ℕ → Behavior
  | 0 => ⊥
  | n + 1 => ap (ap push (bit (a 0))) (initial (a ∘ Nat.succ) n)

theorem initial_mono (a : ℕ → Bool) : Monotone (initial a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero => exact _root_.bot_le
  | succ n ih => exact Behavior.app_mono le_rfl (ih _)

theorem initial_num (a : ℕ → Bool) (n i : ℕ) :
    ap (initial a n) (num i) = if i < n then bit (a i) else ⊥ := by
  induction n generalizing a i with
  | zero => simp [initial, Behavior.bot_apply]
  | succ n ih =>
    rw [initial, push_apply]
    cases i with
    | zero => exact Behavior.k_apply _ _
    | succ i => simp only [num_succ_apply, ih, Nat.succ_lt_succ_iff, Function.comp_apply]

def stream (a : ℕ → Bool) : Completion := ⨆ n, embed (initial a n)

theorem stream_num (a : ℕ → Bool) (i : ℕ) :
    app (stream a) (embed (num i)) = embed (bit (a i)) := by
  rw [stream, iSup_app_embed]
  simp only [app_embed, initial_num]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le (i + 1) ?_)
  · split
    · exact le_rfl
    · exact embed_bot_le _
  · simp

def tables : Completion := ⨆ a, ⨆ n, embed (box (initial a n))

theorem boxes_stream : boxes (Set.range stream) = tables := by
  rw [boxes, iSup_range, tables]
  exact iSup_congr fun a => by
    rw [stream, app_directed_embed _ (initial_mono a).directed_le]
    simp only [app_embed]
    rfl

/-- A missing cell is BOT. -/
def partialTable : List (Option Bool) → Behavior
  | [] => ⊥
  | b :: bs => ap (ap push (b.elim ⊥ bit)) (partialTable bs)

theorem tables_eq_partial : tables = ⨆ bs, embed (box (partialTable bs)) := by
  have fill (bs : List (Option Bool)) : ∃ a n, partialTable bs ≤ initial a n := by
    induction bs with
    | nil => exact ⟨fun _ => false, 0, le_rfl⟩
    | cons b bs ih =>
      obtain ⟨a, n, h⟩ := ih
      refine ⟨(fun i => Nat.casesOn i (b.getD false) a), n + 1,
        Behavior.app_mono (Behavior.app_mono le_rfl ?_) h⟩
      cases b
      · exact _root_.bot_le
      · exact le_rfl
  have list (a : ℕ → Bool) (n : ℕ) : ∃ bs, initial a n = partialTable bs := by
    induction n generalizing a with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨bs, h⟩ := ih (a ∘ Nat.succ)
      exact ⟨some (a 0) :: bs, congrArg (ap (ap push (bit (a 0)))) h⟩
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun n => ?_
    obtain ⟨bs, h⟩ := list a n
    exact le_iSup_of_le bs (by rw [h])
  · refine iSup_le fun bs => ?_
    obtain ⟨a, n, h⟩ := fill bs
    exact le_iSup_of_le a (le_iSup_of_le n ((embed_le_iff _ _).mpr (Behavior.app_mono le_rfl h)))

def extend (b : Bool) : Behavior :=
  lam1 (cst (Algebra.denote .box) ⋆ (cst push ⋆ cst (bit b) ⋆ v0))

theorem extend_apply (b : Bool) (x : Behavior) :
    ap (box x) (extend b) = box (ap (ap push (bit b)) x) := by
  rw [box_apply]
  unfold extend box
  beta

def generate : Behavior := lam1 (cst (Algebra.denote .j) ⋆ cst (box ⊥) ⋆
  (cst (Algebra.denote .j) ⋆ (v0 ⋆ cst (extend false)) ⋆ (v0 ⋆ cst (extend true))))

theorem generate_apply (x : Behavior) :
    ap generate x = box ⊥ ⊔ (ap x (extend false) ⊔ ap x (extend true)) := by
  unfold generate
  simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

theorem generate_eq : embed (fixed generate) = tables := by
  have base : embed (box ⊥) ≤ tables :=
    le_iSup_of_le (fun _ => false) (le_iSup_of_le 0 le_rfl)
  have step (b : Bool) : app tables (embed (extend b)) ≤ tables := by
    rw [tables, iSup_app_embed]
    refine iSup_le fun a => ?_
    rw [iSup_app_embed]
    refine iSup_le fun n => ?_
    rw [app_embed, extend_apply]
    exact le_iSup_of_le (fun i => Nat.casesOn i b a) (le_iSup_of_le (n + 1) le_rfl)
  apply le_antisymm
  · rw [embed_fixed_le_iff]
    intro n
    induction n with
    | zero => exact embed_bot_le _
    | succ n ih =>
      rw [Behavior.unfold, generate_apply, embed_sup, embed_sup]
      exact sup_le base (sup_le ((embed_app_le ih le_rfl).trans (step false))
        ((embed_app_le ih le_rfl).trans (step true)))
  · refine iSup_le fun a => iSup_le fun n => (embed_le_iff _ _).mpr ?_
    induction n generalizing a with
    | zero => rw [fixed_unfold, generate_apply]; exact le_sup_left
    | succ n ih =>
      rw [initial, ← extend_apply, fixed_unfold, generate_apply]
      apply le_sup_of_le_right
      cases a 0
      · exact le_sup_of_le_left (Behavior.app_mono (ih _) le_rfl)
      · exact le_sup_of_le_right (Behavior.app_mono (ih _) le_rfl)

def streamTerm : Term := .app .leastFixedPoint (termOf generate)

theorem streamTerm_eq : embed (Algebra.denote streamTerm) = boxes (Set.range stream) := by
  change embed (ap (Algebra.denote .leastFixedPoint) (Algebra.denote (termOf generate))) = _
  rw [denote_termOf, Behavior.leastFixedPoint_apply, generate_eq, boxes_stream]

/-- Constrain only numerical applications. -/
def total : Set Completion :=
  {x | ∀ i, ∃ b, app x (embed (num i)) = embed (bit b)}

private theorem table_strict (a : ℕ → Bool) (n : ℕ) :
    ap (initial a n) ⊥ = ⊥ := by
  cases n with
  | zero => exact Behavior.bot_apply _
  | succ n => rw [initial, push_apply, Behavior.bot_apply, Behavior.bot_apply]

/-- A constant true function passes every numerical test, but finite
Scott tables are strict. Applying the witness to BOT separates them. -/
theorem tables_lt_total : tables < boxes total := by
  have hsub : Set.range stream ⊆ total := by
    rintro _ ⟨a, rfl⟩ i
    exact ⟨a i, stream_num a i⟩
  apply lt_of_le_not_ge
  · rw [← boxes_stream]
    exact iSup_le fun x => iSup_le fun hx =>
      le_iSup_of_le x (le_iSup_of_le (hsub hx) le_rfl)
  intro h
  have ht : embed (ap K K) ∈ total := by
    intro i
    exact ⟨true, by rw [app_embed, Behavior.k_apply]; rfl⟩
  have hh : embed (box (ap K K)) ≤ tables := by
    refine le_trans ?_ h
    refine le_iSup_of_le _ (le_iSup_of_le ht ?_)
    rw [app_embed]
    exact le_rfl
  have he : app tables (embed (box ⊥)) ≤ BOT := by
    rw [tables, iSup_app_embed]
    refine iSup_le fun a => ?_
    rw [iSup_app_embed]
    refine iSup_le fun n => ?_
    rw [app_embed, box_apply, box_apply, table_strict]
  have hk := (embed_app_le hh (le_refl (embed (box ⊥)))).trans he
  rw [box_apply, box_apply, Behavior.k_apply, embed_le_iff] at hk
  have htop := Behavior.app_mono (Behavior.app_mono hk (le_refl (Top.top : Behavior)))
    (le_refl (⊥ : Behavior))
  rw [Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at htop
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le htop)

end Hstar.Observation.Completion.Streams
