module

public import Hstar.Oracle.Quoting
public import Hstar.ConvergenceUndecidable

/-!
# Extensional codes modulo H*

The extensional code `QUOTE x` of a behavior `x` is the free Scott code of its
least-indexed representative term. Equal behaviors have equal
codes, so `QUOTE` codes H* classes rather than terms. Codes are flat, proper
(neither BOT nor TOP), fixed by `CODE`, and decoded by `EVAL`. `QUOTE` is not
monotone, so no behavior computes it; this module only states its laws.

It also proves the TOP-strictness laws of the free code operations.
-/

@[expose] public noncomputable section

namespace Hstar.Quoting

open Observation Observation.Behavior
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Hstar.PlotkinFlat
open Hstar.ClosedLambda
open Hstar.PartrecCompiler (encodeTerm encodeTerm_injective)

local notation "TOP" => (Top.top : Behavior)

/-! ## TOP strictness of the free code operations -/

theorem EVAL_top : app EVAL TOP = TOP := by rw [EVAL_apply, caseOf_top]

theorem quoteFreeCode_top : app quoteFreeCode TOP = TOP := by rw [quoteFreeCode_apply, caseOf_top]

theorem QAPP_top_left (b : Behavior) : app (app QAPP TOP) b = TOP := by
  change app (app strictApp TOP) b = TOP
  rw [strictApp_apply, force_apply, caseOf_top]

/-! ## Flatness of free codes -/

theorem quote_le_quote_iff (a b : Term) : quote a ≤ quote b ↔ a = b := by
  rw [← termCode_some, ← termCode_some, termCode.val_le_iff]
  constructor
  · intro h
    exact Part.mem_some_iff.mp (h a (Part.mem_some a))
  · rintro rfl
    exact le_rfl

theorem quote_injective : Function.Injective quote := fun a b h =>
  (quote_le_quote_iff a b).mp h.le

theorem not_quote_le_bot (a : Term) : ¬ quote a ≤ ⊥ := by
  intro h
  have := app_mono (le_refl (app eqC (quote a))) h
  rw [eq_bot, eq_quote, ite_eq_left_of_eq_true _ _ (eq_self a)] at this
  exact idB_ne_bot (le_bot_iff.mp this)

theorem not_top_le_quote (a : Term) : ¬ TOP ≤ quote a := by
  intro h
  have h1 := app_mono (le_refl (app eqC (quote a))) h
  rw [eq_top, eq_quote, ite_eq_left_of_eq_true _ _ (eq_self a)] at h1
  have h2 := app_mono h1 (le_refl ⊥)
  rw [top_apply, id_app] at h2
  exact _root_.bot_ne_top (le_antisymm _root_.bot_le h2)

/-! ## Extensional codes -/

theorem exists_repIndex (x : Behavior) : ∃ n, ∃ t, encodeTerm t = n ∧ Algebra.denote t = x :=
  ⟨_, termOf x, rfl, denote_termOf x⟩

open Classical in
/-- The least index of any representative of `x`. -/
def representativeIndex (x : Behavior) : Nat := Nat.find (exists_repIndex x)

open Classical in
/-- Choose the uniquely indexed representative. Fixed numerical ordering
keeps the choice of a raw code independent of any additional oracle. -/
def representative (x : Behavior) : Term := Classical.choose (Nat.find_spec (exists_repIndex x))

theorem encode_representative (x : Behavior) : encodeTerm (representative x) = representativeIndex x := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (exists_repIndex x))).1

theorem denote_representative (x : Behavior) : (Algebra.denote (representative x) : Behavior) = x := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (exists_repIndex x))).2

theorem representative_le {x : Behavior} {t : Term} (h : Algebra.denote t = x) :
    encodeTerm (representative x) ≤ encodeTerm t := by
  classical
  rw [encode_representative, representativeIndex]
  exact Nat.find_min' (exists_repIndex x) ⟨t, rfl, h⟩

theorem representative_eq_iff {x : Behavior} {t : Term} : representative x = t ↔
    Algebra.denote t = x ∧ ∀ u : Term, encodeTerm u < encodeTerm t → Algebra.denote u ≠ x := by
  constructor
  · rintro rfl
    exact ⟨denote_representative x, fun u hu he => (not_le_of_gt hu) (representative_le he)⟩
  · rintro ⟨h, hm⟩
    apply encodeTerm_injective
    apply (representative_le h).antisymm
    exact le_of_not_gt fun he => hm _ he (denote_representative x)

/-- The extensional code of `x` as a free code of its least representative. -/
def QUOTE (x : Behavior) : Behavior := quote (representative x)

theorem termOf_injective : Function.Injective termOf := fun x y h => by
  rw [← denote_termOf x, ← denote_termOf y, h]

theorem representative_injective : Function.Injective representative := fun x y h => by
  rw [← denote_representative x, ← denote_representative y, h]

theorem EVAL_QUOTE (x : Behavior) : app EVAL (QUOTE x) = x := by
  rw [QUOTE, EVAL_quote, denote_representative]

theorem QUOTE_le_QUOTE_iff (x y : Behavior) : QUOTE x ≤ QUOTE y ↔ x = y := by
  rw [QUOTE, QUOTE, quote_le_quote_iff]
  exact representative_injective.eq_iff

theorem QUOTE_injective : Function.Injective QUOTE := fun x y h =>
  (QUOTE_le_QUOTE_iff x y).mp h.le

theorem not_QUOTE_le_bot (x : Behavior) : ¬ QUOTE x ≤ ⊥ := not_quote_le_bot _

theorem not_top_le_QUOTE (x : Behavior) : ¬ TOP ≤ QUOTE x := not_top_le_quote _

theorem not_monotone_QUOTE : ¬ Monotone QUOTE := fun h =>
  _root_.bot_ne_top ((QUOTE_le_QUOTE_iff _ _).mp (h (_root_.bot_le : (⊥ : Behavior) ≤ TOP)))

theorem CODE_QUOTE (x : Behavior) : app CODE (QUOTE x) = QUOTE x := CODE_quote _

theorem CODE_QUOTE_pair {x y : Behavior} (h : x ≠ y) : app CODE (QUOTE x ⊔ QUOTE y) = TOP :=
  CODE_pair (fun he => h (representative_injective he))

open Classical in
theorem eqC_QUOTE (x y : Behavior) : app (app eqC (QUOTE x)) (QUOTE y) = if x = y then idB else ⊥ := by
  rw [QUOTE, QUOTE, eq_quote]
  exact if_congr representative_injective.eq_iff rfl rfl

/-! ## CODE1 is not idempotent

A behavior `y` is uniform when it ignores the four case arguments of a code,
`y s k j a = Z`. Every code test then sees the same value, and `clash y`
is `W (W TOP)` for `W = Z I BOT`. Uniform garbage `x` whose clash adds a
new uniform part makes `CODE1 (CODE1 x)` strictly larger than `CODE1 x`, so `CODE` is
defined as the closure of `CODE1`. -/

/-- `konst n b` ignores `n` arguments and returns `b`. -/
def konst : ℕ → Behavior → Behavior
  | 0, b => b
  | n + 1, b => app kB (konst n b)

@[simp] theorem konst_zero (b : Behavior) : konst 0 b = b := rfl

@[simp] theorem konst_succ_apply (n : ℕ) (b y : Behavior) : app (konst (n + 1) b) y = konst n b :=
  kB_apply _ _

theorem clashBody_diag (y : Behavior) (c : Term) :
    app (app (app clashBody y) (quote c)) (quote c) = ⊥ := by
  rw [clashBody_apply, beq_quote]
  simp [boolB, kB_apply, bot_apply]

section Uniform

variable {y Z : Behavior} (hy : ∀ s k j a, app (app (app (app y s) k) j) a = Z)
include hy

theorem beq_uniform (c : Term) : app (app beqC (quote c)) y = Z := by
  rw [beqC_unfold]
  cases c with
  | s => rw [case_s, isS_apply, caseOf, hy]
  | k => rw [case_k, isK_apply, caseOf, hy]
  | j => rw [case_j, isJ_apply, caseOf, hy]
  | app f g => rw [case_app, eqApp_apply, caseOf, hy]

theorem eq_uniform (c : Term) : app (app eqC (quote c)) y = app (app Z idB) ⊥ := by
  rw [eqC_apply, beq_uniform hy]

theorem clashBody_uniform_ne {c d : Term} (h : c ≠ d) :
    app (app (app clashBody y) (quote c)) (quote d) =
      app (app (app Z idB) ⊥) (app (app (app Z idB) ⊥) TOP) := by
  rw [clashBody_apply, beq_quote, eq_uniform hy, eq_uniform hy]
  simp only [h, decide_false, boolB_false, id_app]

theorem clash_uniform :
    app clash y = app (app (app Z idB) ⊥) (app (app (app Z idB) ⊥) TOP) := by
  refine le_antisymm ((clash_le_iff _ _).mpr fun c d => ?_) ?_
  · by_cases h : c = d
    · subst h
      rw [clashBody_diag]
      exact _root_.bot_le
    · rw [clashBody_uniform_ne hy h]
  · have := (clash_le_iff y _).mp le_rfl .s .k
    rwa [clashBody_uniform_ne hy (by simp)] at this

end Uniform

/-- `b` applied to `n` copies of BOT. -/
def bots : Behavior → ℕ → Behavior
  | b, 0 => b
  | b, n + 1 => bots (app b ⊥) n

theorem bots_mono {a b : Behavior} (h : a ≤ b) (n : ℕ) : bots a n ≤ bots b n := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (app_mono h le_rfl)

/-- The second layer of garbage, `\x1 ... x7. I`. -/
def garbageP : Behavior := konst 7 idB

/-- Uniform garbage whose clash is `garbageP`. -/
def garbageX : Behavior := konst 7 garbageP

theorem CODE1_garbageX : app CODE1 garbageX = garbageX ⊔ garbageP := by
  rw [CODE1_apply, clash_uniform (Z := konst 3 garbageP) (fun _ _ _ _ => by simp [garbageX])]
  simp

theorem CODE1_CODE1_garbageX :
    app CODE1 (app CODE1 garbageX) = garbageX ⊔ garbageP ⊔ (garbageP ⊔ idB) := by
  rw [CODE1_garbageX, CODE1_apply,
    clash_uniform (Z := konst 3 garbageP ⊔ konst 3 idB)
      (fun _ _ _ _ => by simp [garbageX, garbageP, sup_app])]
  simp [sup_app]

theorem not_idB_le_CODE1_garbageX : ¬ idB ≤ garbageX ⊔ garbageP := by
  intro h
  have h1 := bots_mono (app_mono h (le_refl TOP)) 14
  simp [bots, garbageX, garbageP, konst, sup_app, kB_apply, id_app, top_apply] at h1

/-- One round of the flat code check is not idempotent. -/
theorem CODE1_CODE1_ne : app CODE1 (app CODE1 garbageX) ≠ app CODE1 garbageX := by
  intro h
  rw [CODE1_CODE1_garbageX, CODE1_garbageX] at h
  exact not_idB_le_CODE1_garbageX (h ▸ le_sup_right.trans le_sup_right)

theorem not_CODE1_idem : ¬ ∀ x, app CODE1 (app CODE1 x) = app CODE1 x := fun h =>
  CODE1_CODE1_ne (h _)

end Hstar.Quoting
