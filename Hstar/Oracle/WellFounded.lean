module

public import Hstar.Oracle.Bind
public import Hstar.TestableNat
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Coupled

/-! # Exact accessibility by guarded binding on Scott naturals -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Reach

open Hstar.ClosedLambda Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num eqC eq_num)
open Hstar.QLess.Trees (rows ComputesChild embed_rows_le)
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Behavior (box box_apply)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB
local notation "TOP" => embed (Top.top : Behavior)

theorem numeral_eq (n : ℕ) : numeral n = num n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral, num, ih]

def code (x : Behavior) := ap natType x
def valid (x : Behavior) := ap natTest (code x)

theorem code_num (n : ℕ) : code (num n) = num n := by
  rw [← numeral_eq]
  exact natType_numeral _

theorem valid_num (n : ℕ) : valid (num n) = idB := by
  rw [valid, code_num, ← numeral_eq]
  exact natTest_numeral _

theorem cases_code (x : Behavior) :
    valid x = ⊥ ∨ (∃ n, valid x = idB ∧ code x = num n) ∨ valid x = Top.top := by
  rcases natTest_isTest.isSemi (code x) with h | h | h
  · exact .inl h
  · obtain ⟨n, hn⟩ := (nat_total_iff (code x)).mp ⟨natType_isClosure.idempotent x, h⟩
    exact .inr (.inl ⟨n, h, hn.trans (numeral_eq _)⟩)
  · exact .inr (.inr h)

def row (e : Behavior) := lam2 (cst e ⋆ v1 ⋆ v0 ⋆ (cst (Algebra.denote .box) ⋆ v0) ⋆ cst ⊥)

def transition (e : Behavior) := lam1 ((cst natTest ⋆ (cst natType ⋆ v0)) ⋆
  (cst rows ⋆ (cst (row e) ⋆ (cst natType ⋆ v0))))

theorem transition_apply (e x : Behavior) :
    ap (transition e) x = ap (valid x) (ap rows (ap (row e) (code x))) := by
  unfold transition valid code
  beta

def lookup := lam2 ((cst natTest ⋆ (cst natType ⋆ v0)) ⋆
  (cst eqC ⋆ v1 ⋆ (cst natType ⋆ v0)))

theorem lookup_apply (i : ℕ) (x : Behavior) :
    ap (ap lookup (num i)) x = ap (valid x) (ap (ap eqC (num i)) (code x)) := by
  unfold lookup valid code
  beta

theorem lookup_num (i n : ℕ) :
    ap (ap lookup (num i)) (num n) = if i = n then idB else ⊥ := by
  rw [lookup_apply, valid_num, code_num, id_app, eq_num]

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem transition_le (he : ComputesChild e r) (n : ℕ) (z : Completion) :
    embed (ap (transition e) (num n)) ≤ z ↔
      ∀ i, r i n → embed (box (num i)) ≤ z := by
  rw [transition_apply, valid_num, code_num, id_app, embed_rows_le]
  apply forall_congr'
  intro i
  have h (x y : Behavior) : ap (ap (row e) x) y = ap (ap (ap (ap e x) y) (box y)) ⊥ := by
    unfold row box
    beta
  rw [h, he]
  split
  next hr => rw [Behavior.k_apply]; simp [hr]
  next hr => rw [Behavior.falseSelector_apply]; simp [hr, embed_bot_le]

/-- Guard failure contributes partial data, independently of the graph. -/
def partials := enumeration fun x => valid x = ⊥

def states (r : ℕ → ℕ → Prop) : Completion :=
  partials ⊔ ⨆ n, ⨆ (_ : Acc r n), embed (box (num n))

open Classical in
theorem states_lookup (r : ℕ → ℕ → Prop) (i : ℕ) :
    app (states r) (embed (ap lookup (num i))) = if Acc r i then I else BOT := by
  rw [states, sup_app, partials, enumeration_apply, iSup_app_embed]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · refine iSup_le fun x => iSup_le fun hx => ?_
    rw [lookup_apply, hx, Behavior.bot_apply]
    exact embed_bot_le _
  · refine iSup_le fun n => ?_
    rw [iSup_app_embed]
    refine iSup_le fun hn => ?_
    rw [app_embed, box_apply, lookup_num]
    split
    next h => subst i; rw [ite_eq_left hn]
    next => exact embed_bot_le _
  · split
    next hi =>
      apply le_sup_of_le_right
      refine le_iSup_of_le i ?_
      rw [iSup_app_embed]
      refine le_iSup_of_le hi ?_
      rw [app_embed, box_apply, lookup_num, ite_eq_left rfl]
    next => exact embed_bot_le _

theorem states_proper (r : ℕ → ℕ → Prop) : ¬ TOP ≤ states r := by
  refine fun h => enumeration_proper (fun _ => True) (h.trans ?_)
  have h (b : Behavior) : embed (box b) ≤ enumeration (fun _ => True) :=
    le_iSup_of_le b (le_iSup_of_le trivial le_rfl)
  exact sup_le (enumeration_le.mpr fun b _ => h b) (iSup_le fun n => iSup_le fun _ => h _)

theorem mem_states (n : ℕ) : embed (box (num n)) ≤ states r ↔ Acc r n := by
  refine ⟨fun h => ?_, fun hn => le_sup_of_le_right (le_iSup_of_le n (le_iSup_of_le hn le_rfl))⟩
  by_contra hn
  have hh := app_mono h (le_refl (embed (ap lookup (num n))))
  rw [states_lookup, ite_eq_right hn, app_embed, box_apply, lookup_num, ite_eq_left rfl,
    embed_le_iff] at hh
  exact idB_ne_bot (le_antisymm hh _root_.bot_le)

theorem wellFoundedPart_transition (he : ComputesChild e r) :
    wellFoundedPart (transition e) = states r := by
  have introBox (x : Behavior) (hx : embed (ap (transition e) x) ≤ wellFoundedPart (transition e)) :
      embed (box x) ≤ wellFoundedPart (transition e) := by
    apply inductiveSup_closed _ _ _ (Set.mem_univ _)
    rw [app_embed, bind_box]
    exact hx
  apply le_antisymm
  · apply sInf_le
    change ∀ y ∈ Set.univ, app (embed (bind (transition e))) y ≤ states r → y ≤ states r
    apply ruleStep_le.mp
    rw [bind_residual _ (states_proper r)]
    apply enumeration_le.mpr
    intro x hx
    rw [transition_apply] at hx
    rcases cases_code x with hp | ⟨n, hv, hn⟩ | ht
    · exact le_sup_of_le_left (le_iSup_of_le x (le_iSup_of_le hp le_rfl))
    · have hh : embed (ap (transition e) (num n)) ≤ states r := by
        rw [transition_apply, valid_num, code_num, ← hv, ← hn]
        exact hx
      have ha : Acc r n := Acc.intro n fun i hi =>
        (mem_states i).mp ((transition_le he n _).mp hh i hi)
      exact ((embed_le_iff _ _).mpr (Behavior.app_mono le_rfl
        ((natType_isClosure.extensive x).trans_eq hn))).trans ((mem_states n).mpr ha)
    · rw [ht, Behavior.top_apply] at hx
      exact (states_proper r hx).elim
  · refine sup_le (enumeration_le.mpr fun x hx => introBox x ?_)
      (iSup_le fun n => iSup_le fun hn => ?_)
    · rw [transition_apply, hx, Behavior.bot_apply]
      exact embed_bot_le _
    · induction hn with
      | intro n _ ih => exact introBox _ ((transition_le he n _).mpr ih)

open Classical in
theorem readout (he : ComputesChild e r) (i : ℕ) :
    app (wellFoundedPart (transition e)) (embed (ap lookup (num i))) =
      if Acc r i then I else BOT := by rw [wellFoundedPart_transition he, states_lookup]

end Hstar.Observation.Completion.Reach
