module

public import Hstar.A.CompletedPairs
public import Hstar.A.Eventual
public import Hstar.Pomagma.Completed
public import Mathlib.Order.WellFoundedSet
import Hstar.Bohm.Cover
import Hstar.ConjunctionBounds
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedFiniteClosure
import Hstar.Pomagma.SampleCriterion
import Hstar.StrictPairCompleteness
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Hstar.A.Erasure

/-! # Ascending chains, infinite antichains, and universal exact sampling

This module resolves the global reverse well-quasi-order question for exact
sampling of completed callbacks:

1. `wellFounded_of_eventually_sample`: if a completed closure `c` admits
   eventual exact sampling for every completed callback, then `Set.range (app c)`
   admits no infinite strictly increasing chain (`WellFoundedOn (· > ·)`).
2. `antichainClosure`: there is a completed closure `c` whose range is
   `{⊥, TOP} ∪ {embed (botApp n) | n : Nat}`—containing an infinite antichain,
   so `¬ (Set.range (app c)).PartiallyWellOrderedOn (· ≥ ·)`—yet `c` still
   admits exact sampling for every completed callback and commutes with `A`
   after any completed consumer.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Filter Completion ClosedLambda
open Observation.Behavior (applyList ofCode trace_iff_applyList_ne_bot applyList_mono₂
  applyList_append applyList_snoc applyList_bot applyList_top
  samplePair sampleWidth widthPair eraseGate aConstructor ne_top_iff_killed)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "A" => embed Behavior.aConstructor
local notation "trial" => fun b => embed (samplePair b)

private theorem completed_sSup_app_le {S : Set Completion} {x y : Completion}
    (h : ∀ c ∈ S, Completion.app c x ≤ y) : Completion.app (sSup S) x ≤ y := by
  refine iSup_le fun a => iSup_le fun b => ?_
  intro args ha
  obtain ⟨t, ht⟩ := Quotient.exists_rep b.val
  change ofCode t = b.val at ht
  have hmem : (t :: args) ∈ a.val.traces := by
    apply (Behavior.mem_traces_app a.val t args).mp
    change args ∈ (Behavior.app a.val b.val).traces at ha
    rwa [ht]
  obtain ⟨c, hcS, hct⟩ := a.property hmem
  obtain ⟨c0, hc0t, hc0le⟩ := c.covered hct
  have htr : args ∈ (Behavior.app c0 b.val).traces := by
    rw [← ht]
    exact (Behavior.mem_traces_app c0 t args).mpr hc0t
  exact h c hcS (embed_app_le hc0le b.property htr)

private theorem completed_iSup_app {ι : Type*} (g : ι → Completion) (x : Completion) :
    Completion.app (⨆ i, g i) x = ⨆ i, Completion.app (g i) x := by
  refine le_antisymm ?_ (iSup_le fun i => Completion.app_mono (le_iSup g i) le_rfl)
  apply completed_sSup_app_le
  rintro _ ⟨i, rfl⟩
  exact le_iSup (fun i => Completion.app (g i) x) i

private theorem completed_pair_iSup {ι : Type*} (r s : Behavior) (g : ι → Completion) :
    Completion.app (embed (Algebra.pair r s)) (⨆ i, g i) =
      ⨆ i, Completion.app (embed (Algebra.pair r s)) (g i) := by
  have hp (f : Completion) : Completion.app (embed (Algebra.pair r s)) f =
      Completion.app (Completion.app f (embed r)) (embed s) := by
    approximate_completion
    exact Behavior.pair_apply _ _ _
  simp only [hp, completed_iSup_app]

/-! ## Necessity of the ascending chain condition -/

private theorem sampleWidth_pos (b : Nat) : 0 < sampleWidth b := by
  have h := (GenericABind.Label.sec 0).width_gt b
  unfold sampleWidth
  omega

/-- Universal exact sampling for completed callbacks rules out infinite
strictly increasing chains in the closure's range. -/
theorem wellFounded_of_eventually_sample {c : Completion} (hc : isClosure c)
    (hs : ∀ f : Completion, ∀ᶠ b in atTop,
      Completion.app c (Completion.app (trial b) f) =
        Completion.app c (Completion.app A f)) :
    (Set.range (Completion.app c)).WellFoundedOn (· > ·) := by
  rw [Set.wellFoundedOn_iff_no_descending_seq]
  intro y hy
  have hfix (n : Nat) : Completion.app c (y n) = y n := by
    obtain ⟨x, hx⟩ := hy n
    rw [← hx]
    exact idempotent hc x
  let F : Completion := ⨆ n : Nat, Completion.app (embed (eraseGate n)) (y n)
  have htrial (b : Nat) : Completion.app (trial b) F = y (sampleWidth b) := by
    change Completion.app (embed (widthPair (sampleWidth b))) F = y (sampleWidth b)
    rw [widthPair, completed_pair_iSup]
    have hterm (n : Nat) :
        Completion.app (embed (Algebra.pair (ASimpleIdentity.retract aConstructor (sampleWidth b))
          (ASimpleIdentity.idSec (sampleWidth b))))
          (Completion.app (embed (eraseGate n)) (y n)) =
          if n ≤ sampleWidth b then y n else ⊥ :=
      widthPair_eraseGate_completed (sampleWidth_pos b) (y n)
    rw [iSup_congr hterm]
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · split_ifs with h
      · rcases Nat.eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · exact (y.map_rel_iff.mpr hlt).le
      · exact _root_.bot_le
    · refine le_trans ?_ (le_iSup _ (sampleWidth b))
      rw [ite_eq_left le_rfl]
  obtain ⟨b, hb⟩ := (hs F).exists
  rw [htrial b, hfix] at hb
  have hnext : y (sampleWidth b + 1) ≤ Completion.app A F := by
    rw [← aConstructor_eraseGate_completed (sampleWidth b + 1) (y (sampleWidth b + 1))]
    exact Completion.app_mono le_rfl (le_iSup (fun n =>
      Completion.app (embed (eraseGate n)) (y n)) (sampleWidth b + 1))
  have hle : y (sampleWidth b + 1) ≤ y (sampleWidth b) :=
    (hnext.trans (extensive hc _)).trans_eq hb.symm
  have hlt : y (sampleWidth b) < y (sampleWidth b + 1) :=
    y.map_rel_iff.mpr (Nat.lt_succ_self _)
  exact hlt.not_ge hle

/-! ## An infinite antichain closure with universal exact sampling -/

/-- `kPow n x = K (K ... (K x) ...)` ignoring `n` arguments before returning `x`. -/
def kPow : Nat → Behavior → Behavior
  | 0, x => x
  | n + 1, x => Behavior.app K (kPow n x)

theorem kPow_add (a b : Nat) (x : Behavior) : kPow (a + b) x = kPow a (kPow b x) := by
  induction a with
  | zero => simp [kPow]
  | succ a ih =>
    rw [Nat.succ_add, kPow, kPow, ih]

theorem kPow_applyList (n : Nat) (x : Behavior) {xs : List Behavior} (h : xs.length = n) :
    applyList (kPow n x) xs = x := by
  induction n generalizing xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons a ys =>
      rw [kPow, applyList, Behavior.k_apply, ih (Nat.succ.inj h)]

theorem kPow_applyList_append (n : Nat) (x : Behavior) {xs ys : List Behavior}
    (h : xs.length = n) : applyList (kPow n x) (xs ++ ys) = applyList x ys := by
  rw [applyList_append, kPow_applyList n x h]

/-- Combinator realizing `z ↦ kPow n z`. -/
def kPowFn : Nat → Behavior
  | 0 => I
  | n + 1 => lam1 (cst K ⋆ (cst (kPowFn n) ⋆ v0))

theorem kPowFn_apply (n : Nat) (z : Behavior) : Behavior.app (kPowFn n) z = kPow n z := by
  induction n with
  | zero => exact Behavior.identity_apply z
  | succ n ih =>
    unfold kPowFn
    beta
    dsimp only [Fin.cases_zero]
    change Behavior.app K (Behavior.app (kPowFn n) z) = kPow (n + 1) z
    rw [ih]
    rfl

/-- `botApp n z = applyList z (List.replicate n ⊥)`. -/
def botApp : Nat → Behavior
  | 0 => I
  | n + 1 => lam1 (cst (botApp n) ⋆ v0 ⋆ cst ⊥)

theorem botApp_apply (n : Nat) (z : Behavior) :
    Behavior.app (botApp n) z = applyList z (List.replicate n ⊥) := by
  induction n with
  | zero => exact Behavior.identity_apply z
  | succ n ih =>
    unfold botApp
    beta
    dsimp only [Fin.cases_zero]
    change Behavior.app (Behavior.app (botApp n) z) ⊥ = applyList z (List.replicate (n + 1) ⊥)
    rw [ih, List.replicate_succ', applyList_snoc]

theorem botApp_bot (n : Nat) : Behavior.app (botApp n) ⊥ = ⊥ := by
  rw [botApp_apply, applyList_bot]

theorem botApp_ne_bot (n : Nat) : botApp n ≠ ⊥ := by
  intro h
  have he := congrArg (fun f => Behavior.app f TOP) h
  rw [botApp_apply, applyList_top, Behavior.bot_apply] at he
  exact Behavior.bot_ne_top he.symm

theorem botApp_ne_top (n : Nat) : botApp n ≠ TOP := by
  intro h
  have he := congrArg (fun f => Behavior.app f ⊥) h
  rw [botApp_bot, Behavior.top_apply] at he
  exact Behavior.bot_ne_top he

/-- Detector separating `botApp n` (returning `I`) from every `botApp k` with `k ≠ n` (`⊥`). -/
def det (n : Nat) : Behavior :=
  lam1 (cst (botApp (n + 1)) ⋆ (v0 ⋆ cst (kPow n I) ⋆ cst (kPow (n + 1) I)))

theorem det_apply (n : Nat) (f : Behavior) :
    Behavior.app (det n) f =
      applyList (Behavior.app (Behavior.app f (kPow n I)) (kPow (n + 1) I))
        (List.replicate (n + 1) ⊥) := by
  unfold det
  beta
  dsimp only [Fin.cases_zero]
  change Behavior.app (botApp (n + 1))
    (Behavior.app (Behavior.app f (kPow n I)) (kPow (n + 1) I)) = _
  rw [botApp_apply]

theorem det_botApp_self (n : Nat) : Behavior.app (det n) (botApp n) = I := by
  rw [det_apply, botApp_apply, kPow_applyList n I (List.length_replicate ..),
    Behavior.identity_apply, kPow_applyList (n + 1) I (List.length_replicate ..)]

theorem det_botApp_ne {n k : Nat} (h : k ≠ n) : Behavior.app (det n) (botApp k) = ⊥ := by
  rw [det_apply, botApp_apply]
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · have hsplit : kPow n I = kPow k (kPow (n - k) I) := by
      rw [← kPow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    rw [hsplit, kPow_applyList k (kPow (n - k) I) (List.length_replicate ..)]
    have hrep : List.replicate (n + 1) (⊥ : Behavior) =
        List.replicate (n - k - 1) ⊥ ++ (⊥ :: List.replicate (k + 1) ⊥) := by
      rw [← List.replicate_succ, List.replicate_append_replicate]
      congr 1
      omega
    rw [hrep]
    have hcons : applyList (Behavior.app (kPow (n - k) I) (kPow (n + 1) I))
        (List.replicate (n - k - 1) ⊥ ++ (⊥ :: List.replicate (k + 1) ⊥)) =
        applyList (kPow (n - k) I)
          ((kPow (n + 1) I :: List.replicate (n - k - 1) ⊥) ++ (⊥ :: List.replicate (k + 1) ⊥)) :=
      rfl
    rw [hcons, kPow_applyList_append (n - k) I (by simp; omega), applyList,
      Behavior.identity_apply, applyList_bot]
  · have hrep : List.replicate k (⊥ : Behavior) =
        List.replicate n ⊥ ++ (⊥ :: List.replicate (k - n - 1) ⊥) := by
      rw [← List.replicate_succ, List.replicate_append_replicate]
      congr 1
      omega
    rw [hrep, kPow_applyList_append n I (List.length_replicate ..), applyList,
      Behavior.identity_apply, applyList_bot, Behavior.bot_apply, applyList_bot]

theorem botApp_antichain {m n : Nat} (h : botApp m ≤ botApp n) : m = n := by
  by_contra hne
  have hd : I ≤ (⊥ : Behavior) := by
    rw [← det_botApp_self m, ← det_botApp_ne (Ne.symm hne)]
    exact Behavior.app_mono le_rfl h
  have ht := Behavior.app_mono hd (le_refl TOP)
  rw [Behavior.identity_apply, Behavior.bot_apply] at ht
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le ht)

/-- Rounding operator `shiftRound p f z = applyList (f (kPow p z)) (List.replicate p ⊥)`. -/
def shiftRound (p : Nat) : Behavior :=
  lam2 (cst (botApp p) ⋆ (v1 ⋆ (cst (kPowFn p) ⋆ v0)))

theorem shiftRound_apply (p : Nat) (f z : Behavior) :
    Behavior.app (Behavior.app (shiftRound p) f) z =
      applyList (Behavior.app f (kPow p z)) (List.replicate p ⊥) := by
  unfold shiftRound
  beta
  dsimp only [Fin.cases_zero, Fin.cases_succ]
  change Behavior.app (botApp p) (Behavior.app f (Behavior.app (kPowFn p) z)) = _
  rw [botApp_apply, kPowFn_apply]

theorem shiftRound_botApp (p n : Nat) : Behavior.app (shiftRound p) (botApp n) = botApp n := by
  apply Algebra.ext
  intro z
  change Behavior.app (Behavior.app (shiftRound p) (botApp n)) z = Behavior.app (botApp n) z
  rw [shiftRound_apply, botApp_apply, botApp_apply, ← applyList_append,
    List.replicate_append_replicate, Nat.add_comm n p, ← List.replicate_append_replicate,
    kPow_applyList_append p z (List.length_replicate ..)]

/-! ### Böhm extraction for strict non-bottom behaviors -/

private theorem app_top_eq_bot_iff (x : Behavior) : Behavior.app x TOP = ⊥ ↔ x = ⊥ := by
  constructor
  · intro h
    apply le_bot_iff.mp
    apply Behavior.le_of_app_le
    intro a
    rw [Behavior.bot_apply]
    exact (Behavior.app_mono le_rfl _root_.le_top).trans_eq h
  · intro h
    rw [h, Behavior.bot_apply]

private def killEnv (m : Nat) : Fin (m + 1) → Behavior :=
  fun i => if i = Fin.last m then ⊥ else TOP

private theorem killEnv_succ (m : Nat) :
    killEnv (m + 1) = Fin.cases TOP (killEnv m) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [killEnv]
  · intro j
    simp only [killEnv, Fin.cases_succ]
    have h : j.succ = Fin.last (m + 1) ↔ j = Fin.last m := by
      simp [Fin.ext_iff]
    by_cases hj : j = Fin.last m
    · rw [ite_eq_left (h.mpr hj), ite_eq_left hj]
    · rw [ite_eq_right (mt h.mp hj), ite_eq_right hj]

private theorem bohm_inner_extract : ∀ {m : Nat} (t : Bohm (m + 1)),
    t.denote (killEnv m) = ⊥ → t.denote (fun _ => TOP) ≠ ⊥ →
    ∃ d p : Nat, ∀ (z : Behavior) (env : Fin (m + 1) → Behavior),
      env (Fin.last m) = kPow p z → z ≤ applyList (t.denote env) (List.replicate d ⊥)
  | _, .bot, _, ht => (ht (Bohm.denote_bot _)).elim
  | _, .top, hk, _ => by
    rw [Bohm.denote_top] at hk
    exact (Behavior.bot_ne_top hk.symm).elim
  | _, .join x y, hk, ht => by
    rw [Bohm.denote_join, sup_eq_bot_iff] at hk
    rw [Bohm.denote_join] at ht
    by_cases hx : x.denote (fun _ => TOP) ≠ ⊥
    · obtain ⟨d, p, hd⟩ := bohm_inner_extract x hk.1 hx
      refine ⟨d, p, fun z env he => (hd z env he).trans ?_⟩
      rw [Bohm.denote_join]
      exact Behavior.applyList_mono le_sup_left _
    · push Not at hx
      have hy : y.denote (fun _ => TOP) ≠ ⊥ := by
        intro hy
        rw [hx, hy, sup_idem] at ht
        exact ht rfl
      obtain ⟨d, p, hd⟩ := bohm_inner_extract y hk.2 hy
      refine ⟨d, p, fun z env he => (hd z env he).trans ?_⟩
      rw [Bohm.denote_join]
      exact Behavior.applyList_mono le_sup_right _
  | n, .lam body, hk, ht => by
    have hk' : body.denote (killEnv (n + 1)) = ⊥ := by
      rw [killEnv_succ, ← Bohm.denote_lam_apply, hk, Behavior.bot_apply]
    have ht' : body.denote (fun _ => TOP) ≠ ⊥ := by
      have hfun : (fun _ : Fin (n + 2) => TOP) = Fin.cases TOP (fun _ => TOP) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hfun, ← Bohm.denote_lam_apply]
      exact mt (app_top_eq_bot_iff _).mp ht
    obtain ⟨d, p, hd⟩ := bohm_inner_extract body hk' ht'
    refine ⟨d + 1, p, fun z env he => ?_⟩
    rw [List.replicate_succ, applyList, Bohm.denote_lam_apply]
    exact hd z (Fin.cases ⊥ env) (by rw [← Fin.succ_last, Fin.cases_succ]; exact he)
  | n, .kon body, hk, ht => by
    have hk' : body.denote (killEnv n) = ⊥ := by
      rw [← Bohm.denote_kon_apply _ _ TOP, hk, Behavior.bot_apply]
    have ht' : body.denote (fun _ => TOP) ≠ ⊥ := by
      rw [← Bohm.denote_kon_apply _ _ TOP]
      exact mt (app_top_eq_bot_iff _).mp ht
    obtain ⟨d, p, hd⟩ := bohm_inner_extract body hk' ht'
    refine ⟨d + 1, p, fun z env he => ?_⟩
    rw [List.replicate_succ, applyList, Bohm.denote_kon_apply]
    exact hd z env he
  | n, .head v args, hk, _ => by
    by_cases hv : v = Fin.last n
    · subst hv
      refine ⟨0, args.elems.length, fun z env he => ?_⟩
      rw [List.replicate_zero, applyList, Bohm.denote_head_values, he,
        kPow_applyList args.elems.length z (by simp [BohmArgs.values_elems])]
    · exfalso
      rw [Bohm.denote_head_values, show killEnv n v = TOP by simp [killEnv, hv],
        applyList_top] at hk
      exact Behavior.bot_ne_top hk.symm

private theorem bohm_zero_extract : ∀ (t : Bohm 0),
    Behavior.app (t.denote Fin.elim0) ⊥ = ⊥ → t.denote Fin.elim0 ≠ ⊥ →
    ∃ d p : Nat, ∀ z : Behavior,
      z ≤ applyList (Behavior.app (t.denote Fin.elim0) (kPow p z)) (List.replicate d ⊥)
  | .bot, _, ht => (ht (Bohm.denote_bot _)).elim
  | .top, hk, _ => by
    rw [Bohm.denote_top, Behavior.top_apply] at hk
    exact (Behavior.bot_ne_top hk.symm).elim
  | .join x y, hk, ht => by
    rw [Bohm.denote_join, Behavior.sup_app, sup_eq_bot_iff] at hk
    rw [Bohm.denote_join] at ht
    by_cases hx : x.denote Fin.elim0 ≠ ⊥
    · obtain ⟨d, p, hd⟩ := bohm_zero_extract x hk.1 hx
      refine ⟨d, p, fun z => (hd z).trans ?_⟩
      rw [Bohm.denote_join, Behavior.sup_app]
      exact Behavior.applyList_mono le_sup_left _
    · push Not at hx
      have hy : y.denote Fin.elim0 ≠ ⊥ := by
        intro hy
        rw [hx, hy, sup_idem] at ht
        exact ht rfl
      obtain ⟨d, p, hd⟩ := bohm_zero_extract y hk.2 hy
      refine ⟨d, p, fun z => (hd z).trans ?_⟩
      rw [Bohm.denote_join, Behavior.sup_app]
      exact Behavior.applyList_mono le_sup_right _
  | .kon body, hk, ht => by
    exfalso
    rw [Bohm.denote_kon_apply] at hk
    apply ht
    apply le_bot_iff.mp
    apply Behavior.le_of_app_le
    intro a
    rw [Bohm.denote_kon_apply, hk, Behavior.bot_apply]
  | .lam body, hk, ht => by
    have hkill : killEnv 0 = Fin.cases ⊥ Fin.elim0 := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    have hk' : body.denote (killEnv 0) = ⊥ := by
      rw [hkill, ← Bohm.denote_lam_apply]
      exact hk
    have htop : (fun _ : Fin 1 => TOP) = Fin.cases TOP Fin.elim0 := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    have ht' : body.denote (fun _ => TOP) ≠ ⊥ := by
      rw [htop, ← Bohm.denote_lam_apply]
      exact mt (app_top_eq_bot_iff _).mp ht
    obtain ⟨d, p, hd⟩ := bohm_inner_extract body hk' ht'
    refine ⟨d, p, fun z => ?_⟩
    rw [Bohm.denote_lam_apply]
    exact hd z (Fin.cases (kPow p z) Fin.elim0) rfl
  | .head v _, _, _ => Fin.elim0 v

private theorem strict_ne_bot_cases {b : Behavior} (hb : b ≠ ⊥) (hs : Behavior.app b ⊥ = ⊥) :
    (∃ p, Behavior.app (Behavior.app (Behavior.app (shiftRound p) b) I) ⊥ ≠ ⊥) ∨
      (∃ p n, botApp n ≤ Behavior.app (shiftRound p) b) := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep b
  change ofCode c = b at hc
  subst hc
  have hprobe : Probe c [] := (Behavior.trace_iff_applyList_ne_bot (ofCode c) []).mpr hb
  obtain ⟨u, hule, k, hk⟩ := bohm_head_cover c [] hprobe
  have hu_ne : u.denote Fin.elim0 ≠ ⊥ := by
    intro he
    have hconv : Converges (.ofTerm u.compile) := ⟨k, hk⟩
    have hne := (Behavior.converges_iff_ne_bot (.ofTerm u.compile)).mp hconv
    rw [← Behavior.denote_eq, Bohm.denote_compile] at hne
    exact hne he
  have hu_s : Behavior.app (u.denote Fin.elim0) ⊥ = ⊥ :=
    le_bot_iff.mp ((Behavior.app_mono hule le_rfl).trans_eq hs)
  obtain ⟨d, p, hdp⟩ := bohm_zero_extract u hu_s hu_ne
  by_cases hlt : p < d
  · left
    refine ⟨p, fun hbot => ?_⟩
    have hrep : List.replicate d (⊥ : Behavior) =
        (List.replicate p ⊥ ++ [⊥]) ++ List.replicate (d - p - 1) ⊥ := by
      rw [← List.replicate_succ', List.replicate_append_replicate]
      congr 1
      omega
    have h1 := hdp I
    rw [hrep, applyList_append, applyList_append, applyList, applyList] at h1
    have h2 : I ≤ applyList
        (Behavior.app (Behavior.app (Behavior.app (shiftRound p) (ofCode c)) I) ⊥)
        (List.replicate (d - p - 1) ⊥) := by
      rw [shiftRound_apply]
      exact h1.trans (Behavior.applyList_mono
        (Behavior.app_mono (Behavior.applyList_mono (Behavior.app_mono hule le_rfl) _) le_rfl) _)
    rw [hbot, applyList_bot] at h2
    have h3 := Behavior.app_mono h2 (le_refl TOP)
    rw [Behavior.identity_apply, Behavior.bot_apply] at h3
    exact Behavior.bot_ne_top (le_antisymm _root_.bot_le h3)
  · right
    refine ⟨p, p - d, ?_⟩
    apply Behavior.le_of_app_le
    intro z
    rw [botApp_apply, shiftRound_apply]
    have hrep : List.replicate p (⊥ : Behavior) =
        List.replicate d ⊥ ++ List.replicate (p - d) ⊥ := by
      rw [List.replicate_append_replicate]
      congr 1
      omega
    rw [hrep, applyList_append]
    exact Behavior.applyList_mono ((hdp z).trans (Behavior.applyList_mono
      (Behavior.app_mono hule le_rfl) _)) _

private theorem botApp_inf_eq_bot {b : Behavior} (h0 : b ≤ botApp 0) (h1 : b ≤ botApp 1) :
    b = ⊥ := by
  by_contra hb
  have hs : Behavior.app b ⊥ = ⊥ :=
    le_bot_iff.mp ((Behavior.app_mono h0 le_rfl).trans_eq (botApp_bot 0))
  rcases strict_ne_bot_cases hb hs with ⟨p, hp⟩ | ⟨p, n, hn⟩
  · apply hp
    apply le_bot_iff.mp
    have hle := Behavior.app_mono
      (Behavior.app_mono (Behavior.app_mono (le_refl (shiftRound p)) h0) (le_refl I))
      (le_refl (⊥ : Behavior))
    rw [shiftRound_botApp, botApp_apply, List.replicate_zero, applyList,
      Behavior.identity_apply] at hle
    exact hle
  · have hle0 : botApp n ≤ botApp 0 :=
      hn.trans ((Behavior.app_mono le_rfl h0).trans_eq (shiftRound_botApp p 0))
    have hle1 : botApp n ≤ botApp 1 :=
      hn.trans ((Behavior.app_mono le_rfl h1).trans_eq (shiftRound_botApp p 1))
    have e0 := botApp_antichain hle0
    have e1 := botApp_antichain hle1
    omega

/-! ### The completed closure and its exact range -/

/-- The greatest completed operator fixing every `botApp n` from above. -/
def antichainClosure : Completion :=
  sSup { d : Completion | ∃ c0 : Behavior, d = embed c0 ∧
    ∀ n : Nat, Behavior.app c0 (botApp n) ≤ botApp n }

private theorem embed_le_antichainClosure {c0 : Behavior}
    (h : ∀ n : Nat, Behavior.app c0 (botApp n) ≤ botApp n) : embed c0 ≤ antichainClosure :=
  le_sSup ⟨c0, rfl, h⟩

private theorem antichainClosure_botApp_le (n : Nat) :
    Completion.app antichainClosure (embed (botApp n)) ≤ embed (botApp n) := by
  apply completed_sSup_app_le
  rintro _ ⟨c0, rfl, hc0⟩
  rw [app_embed]
  exact (embed_le_iff _ _).mpr (hc0 n)

theorem antichainClosure_isClosure : isClosure antichainClosure := by
  apply closure_of_extensive
  · intro x
    have hi : embed I ≤ antichainClosure :=
      embed_le_antichainClosure fun n => (Behavior.identity_apply _).le
    exact (Completion.identity_apply x).ge.trans (Completion.app_mono hi le_rfl)
  · intro x
    have hcomp : comp antichainClosure antichainClosure ≤ antichainClosure := by
      refine (iSup_embed_below (comp antichainClosure antichainClosure)).ge.trans ?_
      refine iSup_le fun b => ?_
      apply embed_le_antichainClosure
      intro n
      apply (embed_le_iff _ _).mp
      rw [← app_embed]
      refine (Completion.app_mono b.property le_rfl).trans ?_
      rw [Completion.comp_apply]
      exact (Completion.app_mono le_rfl (antichainClosure_botApp_le n)).trans
        (antichainClosure_botApp_le n)
    rw [← Completion.comp_apply]
    exact Completion.app_mono hcomp le_rfl

theorem antichainClosure_botApp (n : Nat) :
    Completion.app antichainClosure (embed (botApp n)) = embed (botApp n) :=
  le_antisymm (antichainClosure_botApp_le n) (extensive antichainClosure_isClosure _)

theorem antichainClosure_bot : Completion.app antichainClosure ⊥ = ⊥ := by
  have hbot : (⊥ : Completion) = embed (⊥ : Behavior) :=
    le_antisymm _root_.bot_le (embed_bot_le _)
  rw [hbot]
  refine le_antisymm ?_ (embed_bot_le _)
  apply completed_sSup_app_le
  rintro _ ⟨c0, rfl, hc0⟩
  rw [app_embed]
  refine (embed_le_iff _ _).mpr (le_of_eq (botApp_inf_eq_bot ?_ ?_))
  · exact (Behavior.app_mono le_rfl _root_.bot_le).trans (hc0 0)
  · exact (Behavior.app_mono le_rfl _root_.bot_le).trans (hc0 1)

private theorem antichainClosure_embed_ne_bot {b : Behavior} (hb : b ≠ ⊥) :
    Completion.app antichainClosure (embed b) = embed TOP ∨
      ∃ n, embed (botApp n) ≤ Completion.app antichainClosure (embed b) := by
  by_cases hs : Behavior.app b ⊥ = ⊥
  · rcases strict_ne_bot_cases hb hs with ⟨p, hp⟩ | ⟨p, n, hn⟩
    · left
      let c0 : Behavior := lam1 (cst Behavior.div ⋆ (cst (shiftRound p) ⋆ v0 ⋆ cst I ⋆ cst ⊥))
      have hc0_apply (f : Behavior) :
          Behavior.app c0 f =
            Behavior.app Behavior.div (Behavior.app (Behavior.app (Behavior.app (shiftRound p) f) I) ⊥) := by
        unfold c0
        beta
      have hc0_le : embed c0 ≤ antichainClosure := by
        apply embed_le_antichainClosure
        intro k
        rw [hc0_apply, shiftRound_botApp, botApp_apply]
        have hbot : Behavior.app (applyList I (List.replicate k ⊥)) ⊥ = ⊥ := by
          cases k with
          | zero => exact Behavior.identity_apply ⊥
          | succ k => rw [List.replicate_succ, applyList, Behavior.identity_apply,
              applyList_bot, Behavior.bot_apply]
        rw [hbot, Behavior.div_bot]
        exact _root_.bot_le
      refine le_antisymm (le_embed_top _) ?_
      have htop : Behavior.app c0 b = TOP := by
        rw [hc0_apply]
        exact Behavior.div_eq_top_of_ne_bot hp
      exact ((embed_le_iff _ _).mpr htop.ge).trans (embed_app_le hc0_le le_rfl)
    · right
      refine ⟨n, ?_⟩
      have hr_le : embed (shiftRound p) ≤ antichainClosure :=
        embed_le_antichainClosure fun k => (shiftRound_botApp p k).le
      exact ((embed_le_iff _ _).mpr hn).trans (embed_app_le hr_le le_rfl)
  · left
    let c0 : Behavior := lam1 (cst Behavior.div ⋆ (v0 ⋆ cst ⊥))
    have hc0_apply (f : Behavior) : Behavior.app c0 f = Behavior.app Behavior.div (Behavior.app f ⊥) := by
      unfold c0
      beta
    have hc0_le : embed c0 ≤ antichainClosure := by
      apply embed_le_antichainClosure
      intro k
      rw [hc0_apply, botApp_bot, Behavior.div_bot]
      exact _root_.bot_le
    refine le_antisymm (le_embed_top _) ?_
    have htop : Behavior.app c0 b = TOP := by
      rw [hc0_apply]
      exact Behavior.div_eq_top_of_ne_bot hs
    exact ((embed_le_iff _ _).mpr htop.ge).trans (embed_app_le hc0_le le_rfl)

private def stackApplyTerm : List Code → Behavior
  | [] => I
  | c :: cs => lam1 (cst (stackApplyTerm cs) ⋆ (v0 ⋆ cst (ofCode c)))

private theorem stackApplyTerm_apply (args : List Code) (f : Behavior) :
    Behavior.app (stackApplyTerm args) f = applyList f (args.map ofCode) := by
  induction args generalizing f with
  | nil => exact Behavior.identity_apply f
  | cons c cs ih =>
    unfold stackApplyTerm
    beta
    dsimp only [Fin.cases_zero]
    exact ih (Behavior.app f (ofCode c))

theorem antichainClosure_apply_eq_botApp {x : Completion} {n : Nat}
    (hne : x ≠ ⊥) (hle : x ≤ embed (botApp n)) :
    Completion.app antichainClosure x = embed (botApp n) := by
  have hnot : ¬ x ≤ embed (⊥ : Behavior) := fun h =>
    hne (le_antisymm (h.trans (embed_bot_le ⊥)) _root_.bot_le)
  have hex : ∃ b : Below x, b.val ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hnot
    refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
    rw [hall b]
  obtain ⟨b, hb⟩ := hex
  have hup : Completion.app antichainClosure x ≤ embed (botApp n) :=
    (Completion.app_mono le_rfl hle).trans_eq (antichainClosure_botApp n)
  rcases antichainClosure_embed_ne_bot hb with htop | ⟨m, hm⟩
  · exfalso
    have hle_top : embed TOP ≤ embed (botApp n) :=
      htop.ge.trans ((Completion.app_mono le_rfl b.property).trans hup)
    exact botApp_ne_top n (le_antisymm _root_.le_top ((embed_le_iff _ _).mp hle_top))
  · have hmn : botApp m ≤ botApp n :=
      (embed_le_iff _ _).mp (hm.trans ((Completion.app_mono le_rfl b.property).trans hup))
    have heq := botApp_antichain hmn
    subst heq
    exact le_antisymm hup (hm.trans (Completion.app_mono le_rfl b.property))

theorem antichainClosure_apply_eq_top {x : Completion}
    (h : ∀ n : Nat, ¬ x ≤ embed (botApp n)) :
    Completion.app antichainClosure x = embed TOP := by
  have hne : x ≠ ⊥ := fun hx => h 0 (hx ▸ _root_.bot_le)
  have hex : ∃ b : Below x, b.val ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hne
    refine le_antisymm ?_ _root_.bot_le
    refine (iSup_embed_below x).ge.trans (iSup_le fun b => ?_)
    rw [hall b]
    exact embed_bot_le _
  obtain ⟨b, hb⟩ := hex
  rcases antichainClosure_embed_ne_bot hb with htop | ⟨n, hn⟩
  · exact le_antisymm (le_embed_top _) (htop.ge.trans (Completion.app_mono le_rfl b.property))
  · obtain ⟨args, hargs_x, hargs_u⟩ := Set.not_subset.mp (h n)
    obtain ⟨b', hb't, hb'le⟩ := x.covered hargs_x
    let c0 : Behavior := lam1 (cst (det n) ⋆ v0 ⋆
      (cst K ⋆ (cst Behavior.div ⋆ (cst (stackApplyTerm args) ⋆ v0))) ⋆ cst ⊥)
    have hc0_apply (f : Behavior) :
        Behavior.app c0 f = Behavior.app (Behavior.app (Behavior.app (det n) f)
          (Behavior.app K (Behavior.app Behavior.div (applyList f (args.map ofCode))))) ⊥ := by
      unfold c0
      beta
      dsimp only [Fin.cases_zero]
      change Behavior.app (Behavior.app (Behavior.app (det n) f)
        (Behavior.app K (Behavior.app Behavior.div (Behavior.app (stackApplyTerm args) f)))) ⊥ = _
      rw [stackApplyTerm_apply]
    have hc0_le : embed c0 ≤ antichainClosure := by
      apply embed_le_antichainClosure
      intro k
      rw [hc0_apply]
      by_cases hkn : k = n
      · subst hkn
        have hbot : applyList (botApp k) (args.map ofCode) = ⊥ :=
          by_contra fun hne' => hargs_u ((trace_iff_applyList_ne_bot _ _).mpr hne')
        rw [hbot, Behavior.div_bot, Behavior.k_bot_eq_bot, det_botApp_self,
          Behavior.identity_apply, Behavior.bot_apply]
        exact _root_.bot_le
      · rw [det_botApp_ne hkn, Behavior.bot_apply, Behavior.bot_apply]
        exact _root_.bot_le
    have hsub : embed (botApp n ⊔ b') ≤ Completion.app antichainClosure x := by
      rw [embed_sup]
      exact sup_le (hn.trans (Completion.app_mono le_rfl b.property))
        (hb'le.trans (extensive antichainClosure_isClosure x))
    have htop : Behavior.app c0 (botApp n ⊔ b') = TOP := by
      rw [hc0_apply]
      have hd1 : I ≤ Behavior.app (det n) (botApp n ⊔ b') := by
        rw [← det_botApp_self n]
        exact Behavior.app_mono le_rfl le_sup_left
      have hd2 : TOP ≤ Behavior.app Behavior.div (applyList (botApp n ⊔ b') (args.map ofCode)) := by
        have hne' : applyList (botApp n ⊔ b') (args.map ofCode) ≠ ⊥ := by
          intro hbot
          have htr := (trace_iff_applyList_ne_bot b' args).mp hb't
          exact htr (le_bot_iff.mp ((Behavior.applyList_mono le_sup_right _).trans_eq hbot))
        exact (Behavior.div_eq_top_of_ne_bot hne').ge
      refine le_antisymm _root_.le_top ?_
      have h1 : TOP ≤ Behavior.app (Behavior.app I (Behavior.app K TOP)) ⊥ := by
        rw [Behavior.identity_apply, Behavior.k_apply]
      exact h1.trans (Behavior.app_mono
        (Behavior.app_mono hd1 (Behavior.app_mono le_rfl hd2)) le_rfl)
    refine le_antisymm (le_embed_top _) ?_
    rw [← idempotent antichainClosure_isClosure x]
    exact ((embed_le_iff _ _).mpr htop.ge).trans (embed_app_le hc0_le hsub)

theorem antichainClosure_fixed_iff (x : Completion) :
    Completion.app antichainClosure x = x ↔
      x = ⊥ ∨ x = embed TOP ∨ ∃ n, x = embed (botApp n) := by
  constructor
  · intro hx
    by_cases hb : x = ⊥
    · exact .inl hb
    by_cases hex : ∃ n, x ≤ embed (botApp n)
    · obtain ⟨n, hn⟩ := hex
      exact .inr (.inr ⟨n, hx.symm.trans (antichainClosure_apply_eq_botApp hb hn)⟩)
    · push Not at hex
      exact .inr (.inl (hx.symm.trans (antichainClosure_apply_eq_top hex)))
  · rintro (rfl | rfl | ⟨n, rfl⟩)
    · exact antichainClosure_bot
    · exact le_antisymm (le_embed_top _) (extensive antichainClosure_isClosure _)
    · exact antichainClosure_botApp n

theorem antichainClosure_not_reverse_wqo :
    ¬ (Set.range (Completion.app antichainClosure)).PartiallyWellOrderedOn (· ≥ ·) := by
  intro hw
  have hmem (n : Nat) : embed (botApp n) ∈ Set.range (Completion.app antichainClosure) :=
    ⟨embed (botApp n), antichainClosure_botApp n⟩
  obtain ⟨i, j, hij, hle⟩ := hw (fun n => ⟨embed (botApp n), hmem n⟩)
  have heq := botApp_antichain ((embed_le_iff _ _).mp hle)
  exact hij.ne heq.symm

/-! ### Exact sampling and fusion for `antichainClosure` -/

theorem antichainClosure_eventually_sample (f : Completion) :
    ∀ᶠ b in atTop, Completion.app antichainClosure (Completion.app (trial b) f) =
      Completion.app antichainClosure (Completion.app A f) := by
  by_cases hb : Completion.app A f = ⊥
  · refine Eventually.of_forall fun b => ?_
    have hle : Completion.app (trial b) f = ⊥ :=
      le_antisymm ((Completion.app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b))
        le_rfl).trans_eq hb) _root_.bot_le
    rw [hb, hle]
  by_cases hex : ∃ n, Completion.app A f ≤ embed (botApp n)
  · obtain ⟨n, hn⟩ := hex
    have htr : ∃ args, args ∈ (Completion.app A f).carrier := by
      by_contra hall
      push Not at hall
      apply hb
      apply le_antisymm _ _root_.bot_le
      intro args ha
      exact (hall args ha).elim
    obtain ⟨args, hargs⟩ := htr
    refine (eventually_sample_trace f args hargs).mono fun b hba => ?_
    have hne : Completion.app (trial b) f ≠ ⊥ := by
      intro he
      have hmem : args ∈ (⊥ : Completion).carrier := he ▸ hba
      have hbot : (⊥ : Completion) = embed (⊥ : Behavior) :=
        le_antisymm _root_.bot_le (embed_bot_le _)
      rw [hbot] at hmem
      change args ∈ (⊥ : Behavior).traces at hmem
      rw [Behavior.traces_bot] at hmem
      exact hmem
    have hle : Completion.app (trial b) f ≤ embed (botApp n) :=
      (Completion.app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b)) le_rfl).trans hn
    rw [antichainClosure_apply_eq_botApp hb hn, antichainClosure_apply_eq_botApp hne hle]
  · push Not at hex
    rw [antichainClosure_apply_eq_top hex]
    obtain ⟨args0, hargs0_A, hargs0_u0⟩ := Set.not_subset.mp (hex 0)
    have hne_nil : args0 ≠ [] := by
      intro hnil
      subst hnil
      apply hargs0_u0
      exact (trace_iff_applyList_ne_bot (botApp 0) []).mpr (botApp_ne_bot 0)
    obtain ⟨a0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne_nil
    have ha0_ne_top : ofCode a0 ≠ TOP := by
      intro htop
      apply hargs0_u0
      change (a0 :: rest) ∈ (botApp 0).traces
      rw [trace_iff_applyList_ne_bot, List.map_cons, applyList, botApp_apply, List.replicate_zero,
        applyList, htop, applyList_top]
      exact Behavior.bot_ne_top.symm
    obtain ⟨M, hM⟩ := (ne_top_iff_killed (ofCode a0)).mp ha0_ne_top
    have hge_M : ∀ k, M ≤ k → (a0 :: rest) ∉ (botApp k).traces := by
      intro k hk hmem
      have hne := (trace_iff_applyList_ne_bot (botApp k) (a0 :: rest)).mp hmem
      apply hne
      rw [List.map_cons, applyList, botApp_apply, ← applyList_append]
      have hrep : List.replicate k (⊥ : Behavior) =
          List.replicate M ⊥ ++ List.replicate (k - M) ⊥ := by
        rw [List.replicate_append_replicate, Nat.add_sub_of_le hk]
      rw [hrep, List.append_assoc, applyList_append, hM, applyList_bot]
    have hlt_M : ∀ k : Fin M, ∃ args ∈ (Completion.app A f).carrier, args ∉ (botApp k.val).traces :=
      fun k => Set.not_subset.mp (hex k.val)
    choose sep hsepA hsepU using hlt_M
    classical
    let S : Finset (List Code) := insert (a0 :: rest) (Finset.univ.image sep)
    have hSA : ∀ args ∈ S, args ∈ (Completion.app A f).carrier := by
      intro args ha
      rcases Finset.mem_insert.mp ha with rfl | himg
      · exact hargs0_A
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
        exact hsepA k
    have hev : ∀ᶠ b in atTop, ∀ args ∈ S, args ∈ (Completion.app (trial b) f).carrier :=
      (eventually_all_finset S).mpr fun args ha => eventually_sample_trace f args (hSA args ha)
    refine hev.mono fun b hSb => ?_
    apply antichainClosure_apply_eq_top
    intro k hle
    by_cases hk : M ≤ k
    · exact hge_M k hk (hle (hSb (a0 :: rest) (Finset.mem_insert_self _ _)))
    · let kf : Fin M := ⟨k, Nat.lt_of_not_ge hk⟩
      exact hsepU kf (hle (hSb (sep kf) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨kf, Finset.mem_univ _, rfl⟩))))

theorem antichainClosure_fusion (h : Completion) : aComm (comp h antichainClosure) :=
  aComm_comp_of_attained h fun f => (antichainClosure_eventually_sample f).exists

/-- Refutation of the global reverse well-quasi-order conjecture: exact
sampling for every completed callback does not imply that the cast range is
reverse well-quasi-ordered. -/
theorem exists_exact_sampling_not_reverse_wqo :
    ∃ c : Completion, isClosure c ∧
      (∀ f : Completion, ∀ᶠ b in atTop,
        Completion.app c (Completion.app (trial b) f) =
          Completion.app c (Completion.app A f)) ∧
      ¬ (Set.range (Completion.app c)).PartiallyWellOrderedOn (· ≥ ·) :=
  ⟨antichainClosure, antichainClosure_isClosure, antichainClosure_eventually_sample,
    antichainClosure_not_reverse_wqo⟩

end Hstar.Pomagma.Completed
