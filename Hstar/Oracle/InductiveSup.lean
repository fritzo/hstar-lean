module

public import Hstar.Oracle.Accessible
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Coupled
import Hstar.Oracle.HyperarithmeticalSupport

/-! # Induction by a single semantic order rule -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

/-- Close under the rule that a conclusion follows when its premises
are below the current bound. -/
def InductiveBound (s : Set Completion) (f x : Completion) : Prop :=
  ∀ y ∈ s, app f y ≤ x → y ≤ x

def ruleStep (s : Set Completion) (f x : Completion) : Completion :=
  ⨆ y ∈ s, ⨆ (_ : app f y ≤ x), y

theorem ruleStep_le {s : Set Completion} {f x z : Completion} :
    ruleStep s f x ≤ z ↔ ∀ y ∈ s, app f y ≤ x → y ≤ z := by
  simp only [ruleStep, iSup_le_iff]

def inductiveSup (s : Set Completion) (f : Completion) : Completion :=
  sInf {x | InductiveBound s f x}

theorem inductiveSup_closed (s : Set Completion) (f : Completion) :
    InductiveBound s f (inductiveSup s f) := by
  intro y hy h
  exact le_sInf fun x hx => hx y hy (h.trans (sInf_le hx))

theorem inductiveSup_eq (s : Set Completion) (f : Completion) :
    inductiveSup s f = sSup {y | y ∈ s ∧ app f y ≤ inductiveSup s f} := by
  have h : sSup {y | y ∈ s ∧ app f y ≤ inductiveSup s f} ≤ inductiveSup s f :=
    sSup_le fun y hy => inductiveSup_closed s f y hy.1 hy.2
  exact le_antisymm (sInf_le (show InductiveBound s f _ from
    fun y hy hh => le_sSup ⟨hy, hh.trans h⟩)) h

def allPairs : Set Completion := {y | ∃ p q, y = pair p q}

theorem inductivePairs_eq (f : Completion) :
    inductiveSup allPairs f =
      sSup {y | ∃ p q, y = pair p q ∧ ∀ x, InductiveBound allPairs f x → app f y ≤ x} := by
  rw [inductiveSup_eq]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨p, q, rfl⟩, h⟩
    exact ⟨p, q, rfl, fun x hx => h.trans (sInf_le hx)⟩
  · rintro ⟨p, q, rfl, h⟩
    exact ⟨⟨p, q, rfl⟩, h _ (inductiveSup_closed _ _)⟩

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.QLess.Trees (rows embed_rows_le ComputesChild)
open Hstar.PartrecCompiler (num recC rec_zero rec_succ)
open Hstar.Plotkin (idB idB_ne_bot id_app)
open Behavior (rawSemi)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB

namespace Cuts

def iterateC (f z : Behavior) : Behavior :=
  ap (ap recC z) (ap (Algebra.denote .k) f)

theorem iterateC_num (f z : Behavior) (n : ℕ) :
    ap (iterateC f z) (num n) = (ap f)^[n] z := by
  unfold iterateC
  induction n with
  | zero => exact rec_zero _ _
  | succ n ih => rw [rec_succ, Behavior.k_apply, ih, Function.iterate_succ_apply']

def token (n : ℕ) : Behavior := Algebra.pair (lower n) (upper n)

def emit : Behavior :=
  lam1 (cst (Algebra.denote .pair) ⋆ (cst (iterateC (ap push idB) (lower 0)) ⋆ v0) ⋆
    (cst (iterateC (ap push ⊥) (upper 0)) ⋆ v0))

theorem emit_num (n : ℕ) : ap emit (num n) = token n := by
  have h (x : Behavior) : ap emit x = Algebra.pair
      (ap (iterateC (ap push idB) (lower 0)) x) (ap (iterateC (ap push ⊥) (upper 0)) x) := by
    unfold emit Algebra.pair
    beta
  rw [h, iterateC_num, iterateC_num, token]
  unfold lower upper
  rw [Function.iterate_succ_apply]
  rfl

def children (e : Behavior) : Behavior :=
  lam2 (cst e ⋆ v1 ⋆ v0 ⋆ (cst emit ⋆ v0) ⋆ cst ⊥)

def premisesRow (e : Behavior) : Behavior :=
  lam2 (cst rawSemi ⋆ (v1 ⋆ (cst probe ⋆ v0)) ⋆ (cst rows ⋆ (cst (children e) ⋆ v0)))

def premises (e : Behavior) : Behavior :=
  lam1 (cst rows ⋆ (cst (premisesRow e) ⋆ v0))

theorem premises_le (e x : Behavior) (z : Completion) :
    embed (ap (premises e) x) ≤ z ↔
      ∀ n, embed (ap (ap rawSemi (ap x (ap probe (num n))))
        (ap rows (ap (children e) (num n)))) ≤ z := by
  have h : ap (premises e) x = ap rows (ap (premisesRow e) x) := by
    unfold premises
    beta
  rw [h, embed_rows_le]
  apply forall_congr'
  intro i
  unfold premisesRow
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem children_le (he : ComputesChild e r) (n : ℕ) (z : Completion) :
    embed (ap rows (ap (children e) (num n))) ≤ z ↔
      ∀ i, r i n → embed (token i) ≤ z := by
  rw [embed_rows_le]
  apply forall_congr'
  intro i
  have h (x y : Behavior) : ap (ap (children e) x) y =
      ap (ap (ap (ap e x) y) (ap emit y)) ⊥ := by
    unfold children
    beta
  rw [h, emit_num, he]
  split
  next hr => rw [Behavior.k_apply]; simp [hr]
  next hr => rw [Behavior.falseSelector_apply]; simp [hr, embed_bot_le]

theorem token_probe (n i : ℕ) :
    ap (token n) (ap probe (num i)) = if i = n then idB else ⊥ := by
  have h := probe_eq i n
  simp only [point, pair, app_embed] at h
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    exact embedding.injective h
  · rw [ite_eq_right hi] at h
    exact embedding.injective h

theorem token_premises_le (he : ComputesChild e r) (n : ℕ) (z : Completion) :
    embed (ap (premises e) (token n)) ≤ z ↔ ∀ i, r i n → embed (token i) ≤ z := by
  rw [premises_le, ← children_le he]
  constructor
  · intro h
    simpa only [token_probe, ite_true, rawSemi_idB, id_app] using h n
  · intro h i
    rw [token_probe]
    split
    next hi => subst i; rw [rawSemi_idB, id_app]; exact h
    next => rw [rawSemi_bot, Behavior.bot_apply]; exact embed_bot_le _

/-- Upper bound retaining every pure behavior that passes only accessible probes. -/
private def safe (r : ℕ → ℕ → Prop) : Completion :=
  ⨆ b : Behavior, ⨆ (_ : ∀ i, ap b (ap probe (num i)) ≠ ⊥ → Acc r i), embed b

private theorem safe_probe (n : ℕ) (h : ¬ Acc r n) :
    app (safe r) (embed (ap probe (num n))) ≤ BOT := by
  rw [safe, iSup_app_embed]
  refine iSup_le fun b => ?_
  rw [iSup_app_embed]
  refine iSup_le fun hb => ?_
  rw [app_embed, show ap b (ap probe (num n)) = ⊥ from by_contra fun hn => h (hb n hn)]

private theorem token_safe (n : ℕ) (h : embed (token n) ≤ safe r) : Acc r n := by
  by_contra hn
  have hh := (embed_app_le h le_rfl).trans (safe_probe n hn)
  rw [token_probe, ite_eq_left rfl, embed_le_iff] at hh
  exact idB_ne_bot (le_antisymm hh _root_.bot_le)

private theorem guard {x : Behavior} (h : x ≠ ⊥) (v : Behavior) :
    v ≤ ap (ap rawSemi x) v := by
  rcases Hstar.TestingLogic.isSemi_rawSemi x with hb | hi | ht
  · exact (h (le_antisymm ((Hstar.TestingLogic.isClosure_rawSemi.extensive x).trans_eq hb)
      _root_.bot_le)).elim
  · rw [hi, Behavior.identity_apply]
  · rw [ht, Behavior.top_apply]
    exact _root_.le_top

private theorem forced (he : ComputesChild e r) {b : Behavior} {z : Completion}
    (h : embed (ap (premises e) b) ≤ z) {n : ℕ} (hn : ap b (ap probe (num n)) ≠ ⊥) :
    ∀ i, r i n → embed (token i) ≤ z := by
  have hh := (premises_le e b z).mp h n
  exact (children_le he n _).mp (((embed_le_iff _ _).mpr (guard hn _)).trans hh)

theorem token_mem (n : ℕ) : embed (token n) ∈ allPairs :=
  ⟨embed (lower n), embed (upper n), by rw [pair, app_embed, app_embed]; rfl⟩

/-- One application of the rule performs universal branching. -/
theorem ruleStep_probe (he : ComputesChild e r) {s : Set Completion} (hs : allPairs ⊆ s)
    (z : Completion) (n : ℕ) :
    app (ruleStep s (embed (premises e)) z) (embed (ap probe (num n))) ≠ BOT ↔
      ∀ i, r i n → embed (token i) ≤ z := by
  constructor
  · intro h i hi
    by_contra hn
    apply h
    apply le_antisymm _ (embed_bot_le _)
    rw [ruleStep, iSup_app_embed]
    refine iSup_le fun y => ?_
    rw [iSup_app_embed]
    refine iSup_le fun _ => ?_
    rw [iSup_app_embed]
    refine iSup_le fun hy => ?_
    rw [app_left]
    refine iSup_le fun b => ?_
    have hb : ap b.val (ap probe (num n)) = ⊥ := by
      by_contra hb
      exact hn (forced he ((embed_app_le le_rfl b.property).trans hy) hb i hi)
    rw [hb]
  · intro h hn
    have hh : embed (token n) ≤ ruleStep s (embed (premises e)) z :=
      (ruleStep_le.mp le_rfl) _ (hs (token_mem n)) (by rw [app_embed, token_premises_le he]; exact h)
    have ht := (embed_app_le hh le_rfl).trans_eq hn
    rw [token_probe, ite_eq_left rfl, embed_le_iff] at ht
    exact idB_ne_bot (le_antisymm ht _root_.bot_le)

/-- No assumption on the shape, purity or determinism of the conclusion. -/
private theorem safe_closed (he : ComputesChild e r) (s : Set Completion) :
    InductiveBound s (embed (premises e)) (safe r) := by
  intro y _ hy
  refine (iSup_embed_below y).ge.trans (iSup_le fun b => le_iSup_of_le b.val ?_)
  suffices good : ∀ n, ap b.val (ap probe (num n)) ≠ ⊥ → Acc r n from
    le_iSup_of_le good le_rfl
  intro n hn
  exact Acc.intro n fun i hi =>
    token_safe i (forced he ((embed_app_le le_rfl b.property).trans hy) hn i hi)

theorem token_le (he : ComputesChild e r) {s : Set Completion} (hs : allPairs ⊆ s)
    (n : ℕ) (h : Acc r n) : embed (token n) ≤ inductiveSup s (embed (premises e)) := by
  induction h with
  | intro n _ ih =>
    apply inductiveSup_closed
    · exact hs (token_mem n)
    · rw [app_embed, token_premises_le he]
      exact ih

theorem inductive_probe (he : ComputesChild e r) {s : Set Completion} (hs : allPairs ⊆ s)
    (n : ℕ) :
    app (inductiveSup s (embed (premises e))) (embed (ap probe (num n))) ≠ BOT ↔ Acc r n := by
  constructor
  · intro h
    by_contra hn
    exact h (le_antisymm ((app_mono (sInf_le (safe_closed he s)) le_rfl).trans
      (safe_probe n hn)) (embed_bot_le _))
  · intro hn h
    have hh := (embed_app_le (token_le he hs n hn) le_rfl).trans_eq h
    rw [token_probe, ite_eq_left rfl, embed_le_iff] at hh
    exact idB_ne_bot (le_antisymm hh _root_.bot_le)

end Cuts

open Cuts

/-- The same finite program works for the pair rule and the unrestricted
rule. The generating rule itself refers only to application and order. -/
theorem inductiveSup_hard :
    ∃ t : Term, ∀ s : Set Completion, allPairs ⊆ s →
      let w := inductiveSup s (embed (Algebra.denote t))
      (∀ p : ℕ → Prop, Coanalytic p → Detects w p) ∧ ∀ b : Behavior, w ≠ embed b := by
  obtain ⟨edge, root, hedge, hroot, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
  refine ⟨termOf (premises e), fun s hs => ?_⟩
  rw [denote_termOf]
  have hard (p : ℕ → Prop) (hp : Coanalytic p) :
      Detects (inductiveSup s (embed (premises e))) p := by
    obtain ⟨f, hf, h⟩ := coanalytic_reduces_to_tableIndex hp
    exact ⟨root ∘ f, hroot.comp hf, fun n =>
      (inductive_probe he hs _).trans ((ha _).symm.trans (h n))⟩
  refine ⟨hard, fun b hb => ?_⟩
  have h := hard _ tableIndex_coanalytic
  rw [hb] at h
  exact tableIndex_not_hyperarithmetical h.hyper

end Hstar.Observation.Completion
