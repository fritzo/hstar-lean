module

public import Hstar.A.Erasure
import Hstar.ConjunctionBounds
import Hstar.NatDegree
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.SelectionData
public import Hstar.A.CompletedPairs
public import Hstar.A.Eventual
public import Hstar.JoinDegreeCalculus
public import Hstar.TestableNat

/-! # Argument erasure separates Scott natural comparisons from spine attainment

The recursive callback `spineCallback` erases one more section argument at
each Scott successor step:

```text
loop d = r (d (s (S (loop (next d)))))
f r s = loop (erase 1)
```

On the canonical pair of positive width `w` it returns exactly `w`
successors over `⊥`, so `A f = natType (A f) = fixed S`. Every single
admissible pair—concrete or completed—and every finite join of admissible
pairs lands below some finite partial numeral `unfold S n < fixed S`.
Thus `natType_eventually_comparison` does not upgrade to attainment of the
infinite successor spine.
-/

@[expose] public noncomputable section

namespace Hstar.Counterexamples.NatSpineSample

open Observation (Behavior Completion)
open Observation.Behavior ClosedLambda TypeConstruction TestingLogic.Testable
open ASimpleIdentity (retract idSec)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

/-- Step of the argument-erasure loop:
`loopBody r s l d = r (d (s (SUC (l (eraseNext d)))))`. -/
def loopBody : Behavior :=
  lam4 (v3 ⋆ (v0 ⋆ (v2 ⋆ (cst SUC ⋆ (v1 ⋆ (cst eraseNext ⋆ v0))))))

theorem loopBody_apply (r s l d : Behavior) :
    app (app (app (app loopBody r) s) l) d =
      app r (app d (app s (app SUC (app l (app eraseNext d))))) := by
  unfold loopBody
  beta

def spineLoop (r s : Behavior) : Behavior :=
  fixed (app (app loopBody r) s)

theorem spineLoop_unfold (r s d : Behavior) :
    app (spineLoop r s) d =
      app r (app d (app s (app SUC (app (spineLoop r s) (app eraseNext d))))) := by
  conv_lhs => rw [spineLoop, fixed_unfold]
  exact loopBody_apply r s (spineLoop r s) d

/-- Closed SKJ callback building one Scott successor per surviving argument erasure. -/
def spineCallback : Behavior :=
  lam2 (cst Y ⋆ (cst loopBody ⋆ v1 ⋆ v0) ⋆ cst (erase 1))

theorem spineCallback_apply (r s : Behavior) :
    app (app spineCallback r) s = app (spineLoop r s) (erase 1) := by
  unfold spineCallback
  beta
  dsimp only [Fin.cases_zero, Fin.cases_succ]
  change app (app Y (app (app loopBody r) s)) (erase 1) = _
  rw [leastFixedPoint_apply]
  rfl

private theorem widthPair_loop_eq {w : Nat} (hw : 0 < w) :
    ∀ k ≤ w,
      app (spineLoop (retract aConstructor w) (idSec w)) (erase (w + 1 - k)) =
        unfold SUC k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.sub_zero, spineLoop_unfold]
    exact retract_erase_idSec_eq_bot hw (Nat.lt_succ_self w) _
  | succ k ih =>
    intro hk
    rw [spineLoop_unfold]
    have hstep : app eraseNext (erase (w + 1 - (k + 1))) = erase (w + 1 - k) := by
      rw [← erase_succ]
      congr 1
      omega
    rw [hstep, ih (by omega)]
    exact retract_erase_idSec_eq hw (by omega) (app SUC (unfold SUC k))

theorem widthPair_spineCallback {w : Nat} (hw : 0 < w) :
    app (widthPair w) spineCallback = unfold SUC w := by
  rw [widthPair, Behavior.pair_apply, spineCallback_apply]
  simpa only [Nat.add_sub_cancel_left] using widthPair_loop_eq hw w le_rfl

private theorem erase_two_inr (y : Behavior) : app (erase 2) (app SUC y) = ⊥ := by
  apply erase_eq_bot_of_applyList_bot
  change app (app (inr y) ⊥) ⊥ = ⊥
  rw [inr_apply, bot_apply]

private theorem erase_one_inr (y : Behavior) : app (erase 1) (app SUC y) = app SUC y := by
  apply Algebra.ext
  intro l
  apply Algebra.ext
  intro r
  change app (app (app (erase 1) (inr y)) l) r = app (app (inr y) l) r
  rw [erase_succ_apply, k_apply, erase_zero, Behavior.identity_apply, inr_apply, inr_apply]

theorem widthPair_zero_spineCallback :
    app (widthPair 0) spineCallback = unfold SUC 1 := by
  rw [widthPair, Behavior.pair_apply, spineCallback_apply]
  change app (spineLoop I I) (erase 1) = app SUC ⊥
  rw [spineLoop_unfold, Behavior.identity_apply, Behavior.identity_apply]
  have h2 : app (spineLoop I I) (app eraseNext (erase 1)) = ⊥ := by
    change app (spineLoop I I) (erase 2) = ⊥
    rw [spineLoop_unfold, Behavior.identity_apply, Behavior.identity_apply]
    exact erase_two_inr _
  rw [h2, erase_one_inr]

theorem aConstructor_spineCallback :
    app aConstructor spineCallback = fixed SUC := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff_widthPair spineCallback [] _).mpr
    intro w
    change app (app spineCallback (retract aConstructor w)) (idSec w) ≤ fixed SUC
    rw [← Behavior.pair_apply, ← widthPair]
    cases w with
    | zero =>
      rw [widthPair_zero_spineCallback]
      exact unfold_le_fixed SUC 1
    | succ w =>
      rw [widthPair_spineCallback (Nat.succ_pos w)]
      exact unfold_le_fixed SUC (w + 1)
  · apply (Completion.embed_le_iff _ _).mp
    apply (Completion.embed_fixed_le_iff _ _).mpr
    intro n
    apply (Completion.embed_le_iff _ _).mpr
    cases n with
    | zero => exact _root_.bot_le
    | succ n =>
      rw [← widthPair_spineCallback (Nat.succ_pos n)]
      exact app_mono (widthPair_le (n + 1)) le_rfl

theorem natType_aConstructor_spineCallback :
    app natType (app aConstructor spineCallback) = fixed SUC := by
  rw [aConstructor_spineCallback, natLimit_closed]

theorem fixed_suc_ne_bot : fixed SUC ≠ ⊥ := by
  intro h
  have he := congrArg (fun x => app (app (app x ⊥) (app K I)) TOP) h
  rw [fixed_unfold] at he
  change app (app (app (inr (fixed SUC)) ⊥) (app K I)) TOP =
    app (app (app ⊥ ⊥) (app K I)) TOP at he
  rw [inr_apply, k_apply, Behavior.identity_apply, bot_apply, bot_apply, bot_apply] at he
  exact Behavior.bot_ne_top he.symm

theorem fixed_suc_ne_top : fixed SUC ≠ TOP := by
  intro h
  have he := congrArg (fun x => app (app x ⊥) (app K ⊥)) h
  rw [fixed_unfold] at he
  change app (app (inr (fixed SUC)) ⊥) (app K ⊥) = app (app TOP ⊥) (app K ⊥) at he
  rw [inr_apply, k_apply, top_apply, top_apply] at he
  exact Behavior.bot_ne_top he

theorem unfold_suc_lt_fixed (n : Nat) : unfold SUC n < fixed SUC := by
  refine lt_of_le_not_ge (unfold_le_fixed SUC n) fun h => fixed_suc_ne_bot (le_bot_iff.mp ?_)
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [fixed_unfold] at h
    exact SelectionBound.inr_reflect _ _ h

private theorem sampleWidth_pos (b : Nat) : 0 < sampleWidth b := by
  have h := (GenericABind.Label.sec 0).width_gt b
  unfold sampleWidth
  omega

theorem natType_samplePair_spineCallback (b : Nat) :
    app natType (app (samplePair b) spineCallback) = unfold SUC (sampleWidth b) := by
  rw [samplePair, widthPair_spineCallback (sampleWidth_pos b), nat_partial_closed]

theorem natType_samplePair_spineCallback_lt (b : Nat) :
    app natType (app (samplePair b) spineCallback) <
      app natType (app aConstructor spineCallback) := by
  rw [natType_samplePair_spineCallback, natType_aConstructor_spineCallback]
  exact unfold_suc_lt_fixed _

/-! ### Impossibility for every concrete admissible pair and finite join -/

private theorem spineLoop_le_fixed {r s : Behavior} (h : Algebra.Admissible r s)
    {d : Behavior} (hd : d ≤ I) :
    app (spineLoop r s) d ≤ fixed SUC := by
  have hall : ∀ k d, d ≤ I → app (unfold (app (app loopBody r) s) k) d ≤ fixed SUC := by
    intro k
    induction k with
    | zero =>
      intro d _
      rw [unfold, bot_apply]
      exact _root_.bot_le
    | succ k ih =>
      intro d hd
      change app (app (app (app loopBody r) s) (unfold (app (app loopBody r) s) k)) d ≤ fixed SUC
      rw [loopBody_apply]
      have h1 : app (unfold (app (app loopBody r) s) k) (app eraseNext d) ≤ fixed SUC :=
        ih _ (eraseNext_le_identity hd)
      have h2 : app d (app s (app SUC (app (unfold (app (app loopBody r) s) k)
          (app eraseNext d)))) ≤ app s (fixed SUC) := by
        refine ((app_mono hd le_rfl).trans_eq (Behavior.identity_apply _)).trans ?_
        exact app_mono le_rfl ((app_mono le_rfl h1).trans (fixed_unfold SUC).ge)
      exact (app_mono le_rfl h2).trans ((Algebra.admissible_iff r s).mp h (fixed SUC))
  exact (fixed_app_le_iff_unfold _ _ _).mpr fun k => hall k d hd

private theorem spineLoop_le_unfold_of_bot {r s : Behavior} (h : Algebra.Admissible r s) :
    ∀ n k, app (spineLoop r s) (erase (k + n + 1)) = ⊥ →
      app (spineLoop r s) (erase (k + 1)) ≤ unfold SUC n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simpa only [Nat.add_zero, unfold] using hk.le
  | succ n ih =>
    intro k hk
    rw [spineLoop_unfold]
    have hstep : app eraseNext (erase (k + 1)) = erase ((k + 1) + 1) := rfl
    rw [hstep]
    have h1 : app (spineLoop r s) (erase ((k + 1) + 1)) ≤ unfold SUC n :=
      ih (k + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hk)
    have h2 : app (erase (k + 1)) (app s (app SUC (app (spineLoop r s)
        (erase ((k + 1) + 1))))) ≤ app s (unfold SUC (n + 1)) := by
      refine ((app_mono (erase_le_identity _) le_rfl).trans_eq (Behavior.identity_apply _)).trans ?_
      exact app_mono le_rfl (app_mono le_rfl h1)
    exact (app_mono le_rfl h2).trans ((Algebra.admissible_iff r s).mp h _)

theorem admissible_spineCallback_le_unfold {r s : Behavior} (h : Algebra.Admissible r s) :
    ∃ n, app (app spineCallback r) s ≤ unfold SUC n := by
  by_cases hex : ∃ n, app (spineLoop r s) (erase (n + 1)) = ⊥
  · obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    rw [spineCallback_apply]
    exact spineLoop_le_unfold_of_bot h n 0 (by simpa using hn)
  exfalso
  push Not at hex
  have hr_ne : r ≠ ⊥ := by
    intro hr
    have h0 := hex 0
    rw [spineLoop_unfold, hr, bot_apply] at h0
    exact h0 rfl
  have hr_top : app r TOP = TOP :=
    app_top_eq_top_of_strict_of_ne_bot r (retract_strict h) hr_ne
  have hs_top : app s (fixed SUC) = TOP := by
    by_contra hs_ne
    obtain ⟨m, hm⟩ := (ne_top_iff_killed _).mp hs_ne
    have hm1 : applyList (app s (fixed SUC)) (List.replicate (m + 1) ⊥) = ⊥ := by
      rw [List.replicate_succ', applyList_snoc, hm, bot_apply]
    have her : app (erase (m + 1)) (app s (fixed SUC)) = ⊥ :=
      erase_eq_bot_of_applyList_bot hm1
    have hle : app (spineLoop r s) (erase (m + 1)) ≤ ⊥ := by
      rw [spineLoop_unfold]
      have h1 : app SUC (app (spineLoop r s) (app eraseNext (erase (m + 1)))) ≤ fixed SUC :=
        (app_mono le_rfl (spineLoop_le_fixed h (erase_le_identity (m + 2)))).trans
          (fixed_unfold SUC).ge
      exact (app_mono le_rfl (app_mono le_rfl (app_mono le_rfl h1))).trans_eq
        (by rw [her, retract_strict h])
    exact hex m (le_bot_iff.mp hle)
  have htop_le : TOP ≤ fixed SUC := by
    rw [← hr_top, ← hs_top]
    exact (Algebra.admissible_iff r s).mp h (fixed SUC)
  exact fixed_suc_ne_top (le_antisymm _root_.le_top htop_le)

theorem natType_admissible_spineCallback_lt {r s : Behavior} (h : Algebra.Admissible r s) :
    app natType (app (app spineCallback r) s) < app natType (app aConstructor spineCallback) := by
  obtain ⟨n, hn⟩ := admissible_spineCallback_le_unfold h
  rw [natType_aConstructor_spineCallback]
  exact ((app_mono le_rfl hn).trans_eq (nat_partial_closed n)).trans_lt (unfold_suc_lt_fixed n)

private theorem unfold_suc_mono : Monotone (unfold SUC) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact _root_.bot_le
  | succ n ih => exact app_mono le_rfl ih

theorem natType_finset_admissible_spineCallback_lt (ps : Finset JoinDegree.Instance) :
    app natType (ps.sup (JoinDegree.callback spineCallback)) <
      app natType (app aConstructor spineCallback) := by
  have hex : ∀ p : JoinDegree.Instance, ∃ n, JoinDegree.callback spineCallback p ≤ unfold SUC n :=
    fun p => admissible_spineCallback_le_unfold p.property
  choose bound hbound using hex
  let N := ps.sup bound
  have hle : ps.sup (JoinDegree.callback spineCallback) ≤ unfold SUC N :=
    Finset.sup_le fun p hp => (hbound p).trans (unfold_suc_mono (Finset.le_sup hp))
  rw [natType_aConstructor_spineCallback]
  exact ((app_mono le_rfl hle).trans_eq (nat_partial_closed N)).trans_lt (unfold_suc_lt_fixed N)

/-! ### Impossibility for every completed admissible pair -/

private theorem completed_app_top_of_strict {r : Completion}
    (hs : Completion.app r (Completion.embed (⊥ : Behavior)) = Completion.embed (⊥ : Behavior))
    (hr : r ≠ Completion.embed (⊥ : Behavior)) :
    Completion.app r (Completion.embed TOP) = Completion.embed TOP := by
  have hnot : ¬ r ≤ Completion.embed (⊥ : Behavior) := fun h =>
    hr (le_antisymm h (Completion.embed_bot_le r))
  have hex : ∃ b : Completion.Below r, b.val ≠ ⊥ := by
    by_contra hall
    push Not at hall
    apply hnot
    refine (Completion.iSup_embed_below r).ge.trans (iSup_le fun b => ?_)
    rw [hall b]
  obtain ⟨b, hb⟩ := hex
  have hbs : app b.val ⊥ = ⊥ := by
    have h1 := Completion.embed_app_le b.property (le_refl (Completion.embed (⊥ : Behavior)))
    rw [hs] at h1
    exact le_bot_iff.mp ((Completion.embed_le_iff _ _).mp h1)
  have hbt := app_top_eq_top_of_strict_of_ne_bot b.val hbs hb
  refine le_antisymm (Completion.le_embed_top _) ?_
  exact ((Completion.embed_le_iff _ _).mpr hbt.ge).trans
    (Completion.embed_app_le b.property (le_refl (Completion.embed TOP)))

private theorem completed_erase_eq_bot_of_ne_top {u : Completion}
    (hu : u ≠ Completion.embed TOP) :
    ∃ m, Completion.app (Completion.embed (erase (m + 1))) u = Completion.embed (⊥ : Behavior) := by
  have hnot : ¬ Completion.embed TOP ≤ u := fun h =>
    hu (le_antisymm (Completion.le_embed_top u) h)
  obtain ⟨args, _, hnotin⟩ := Set.not_subset.mp hnot
  refine ⟨args.length, le_antisymm ?_ (Completion.embed_bot_le _)⟩
  rw [Completion.app_right]
  refine iSup_le fun b => (Completion.embed_le_iff _ _).mpr ?_
  apply le_of_eq
  apply erase_eq_bot_of_applyList_bot
  by_contra hne
  have htr : args ∈ b.val.traces := by
    rw [trace_iff_applyList_ne_bot]
    intro he
    apply hne
    have hl : applyList b.val (List.replicate args.length ⊥) ≤ applyList b.val (args.map ofCode) := by
      have hrel : List.Forall₂ (· ≤ ·) (List.replicate args.length (⊥ : Behavior))
          (args.map ofCode) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun i _ _ => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_replicate]
        exact _root_.bot_le
      exact applyList_mono₂ le_rfl hrel
    have hbot : applyList b.val (List.replicate args.length ⊥) = ⊥ :=
      le_bot_iff.mp (hl.trans_eq he)
    rw [List.replicate_succ', applyList_snoc, hbot, bot_apply]
  exact hnotin (b.property htr)

private theorem completed_sSup_app_le {S : Set Completion} {x y : Completion}
    (h : ∀ c ∈ S, Completion.app c x ≤ y) : Completion.app (sSup S) x ≤ y := by
  refine iSup_le fun a => iSup_le fun b => ?_
  intro args ha
  obtain ⟨t, ht⟩ := Quotient.exists_rep b.val
  change ofCode t = b.val at ht
  have hmem : (t :: args) ∈ a.val.traces := by
    apply (Behavior.mem_traces_app a.val t args).mp
    change args ∈ (app a.val b.val).traces at ha
    rwa [ht]
  obtain ⟨c, hcS, hct⟩ := a.property hmem
  obtain ⟨c0, hc0t, hc0le⟩ := c.covered hct
  have htr : args ∈ (app c0 b.val).traces := by
    rw [← ht]
    exact (Behavior.mem_traces_app c0 t args).mpr hc0t
  exact h c hcS (Completion.embed_app_le hc0le b.property htr)

theorem completed_admissible_spineCallback_le_unfold {r s : Completion}
    (h : Completion.comp r s ≤ Completion.embed I) :
    ∃ n, Completion.app (Completion.app (Completion.embed spineCallback) r) s ≤
      Completion.embed (unfold SUC n) := by
  let L := Completion.app (Completion.embed Y)
    (Completion.app (Completion.app (Completion.embed loopBody) r) s)
  have hcb : Completion.app (Completion.app (Completion.embed spineCallback) r) s =
      Completion.app L (Completion.embed (erase 1)) := by
    change Completion.app (Completion.app (Completion.embed spineCallback) r) s =
      Completion.app (Completion.app (Completion.embed Y)
        (Completion.app (Completion.app (Completion.embed loopBody) r) s))
        (Completion.embed (erase 1))
    approximate_completion
    exact (spineCallback_apply _ _).trans (by rw [spineLoop, ← leastFixedPoint_apply])
  have hunfold (d : Completion) :
      Completion.app L d = Completion.app r (Completion.app d
        (Completion.app s (Completion.app (Completion.embed SUC)
          (Completion.app L (Completion.app (Completion.embed eraseNext) d))))) := by
    change Completion.app (Completion.app (Completion.embed Y)
      (Completion.app (Completion.app (Completion.embed loopBody) r) s)) d = _
    approximate_completion
    rw [leastFixedPoint_apply]
    exact spineLoop_unfold _ _ _
  have hadm (x : Completion) : Completion.app r (Completion.app s x) ≤ x := by
    rw [← Completion.comp_apply]
    exact (Completion.app_mono h le_rfl).trans_eq (Completion.identity_apply x)
  have hstrict : Completion.app r (Completion.embed (⊥ : Behavior)) =
      Completion.embed (⊥ : Behavior) :=
    le_antisymm ((Completion.app_mono le_rfl (Completion.embed_bot_le _)).trans (hadm _))
      (Completion.embed_bot_le _)
  have hstep_app (l d : Completion) :
      Completion.app (Completion.app (Completion.app (Completion.app (Completion.embed loopBody) r)
        s) l) d =
      Completion.app r (Completion.app d
        (Completion.app s (Completion.app (Completion.embed SUC)
          (Completion.app l (Completion.app (Completion.embed eraseNext) d))))) := by
    approximate_completion
    exact loopBody_apply _ _ _ _
  have hL_le (k : Nat) : Completion.app L (Completion.embed (erase k)) ≤
      Completion.embed (fixed SUC) := by
    let S : Set Completion := { d | ∀ j : Nat, Completion.app d (Completion.embed (erase j)) ≤
      Completion.embed (fixed SUC) }
    let M : Completion := sSup S
    have hM (j : Nat) : Completion.app M (Completion.embed (erase j)) ≤
        Completion.embed (fixed SUC) :=
      completed_sSup_app_le fun c hc => hc j
    have hstepM : Completion.app (Completion.app (Completion.app (Completion.embed loopBody) r) s) M ≤
        M := by
      apply le_sSup
      intro j
      rw [hstep_app, Completion.app_embed]
      have h1 : Completion.app (Completion.embed SUC)
          (Completion.app M (Completion.embed (erase (j + 1)))) ≤
          Completion.embed (fixed SUC) := by
        refine (Completion.app_mono le_rfl (hM (j + 1))).trans ?_
        rw [Completion.app_embed, ← fixed_unfold SUC]
      have h2 : Completion.app (Completion.embed (erase j))
          (Completion.app s (Completion.app (Completion.embed SUC)
            (Completion.app M (Completion.embed (erase (j + 1)))))) ≤
          Completion.app s (Completion.embed (fixed SUC)) := by
        refine ((Completion.app_mono ((Completion.embed_le_iff _ _).mpr (erase_le_identity j))
          le_rfl).trans_eq (Completion.identity_apply _)).trans ?_
        exact Completion.app_mono le_rfl h1
      exact (Completion.app_mono le_rfl h2).trans (hadm _)
    have hLM : L ≤ M := Completion.Y_le hstepM
    exact (Completion.app_mono hLM le_rfl).trans (hM k)
  have hle_unfold : ∀ n k,
      Completion.app L (Completion.embed (erase (k + n + 1))) = Completion.embed (⊥ : Behavior) →
      Completion.app L (Completion.embed (erase (k + 1))) ≤ Completion.embed (unfold SUC n) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      simpa only [Nat.add_zero, unfold] using hk.le
    | succ n ih =>
      intro k hk
      rw [hunfold, Completion.app_embed]
      have h1 : Completion.app L (Completion.embed (erase ((k + 1) + 1))) ≤
          Completion.embed (unfold SUC n) :=
        ih (k + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hk)
      have h2 : Completion.app (Completion.embed (erase (k + 1)))
          (Completion.app s (Completion.app (Completion.embed SUC)
            (Completion.app L (Completion.embed (erase ((k + 1) + 1)))))) ≤
          Completion.app s (Completion.embed (unfold SUC (n + 1))) := by
        refine ((Completion.app_mono ((Completion.embed_le_iff _ _).mpr (erase_le_identity _))
          le_rfl).trans_eq (Completion.identity_apply _)).trans ?_
        refine Completion.app_mono le_rfl ?_
        exact (Completion.app_mono le_rfl h1).trans (by rw [Completion.app_embed]; rfl)
      exact (Completion.app_mono le_rfl h2).trans (hadm _)
  by_cases hex : ∃ n, Completion.app L (Completion.embed (erase (n + 1))) =
      Completion.embed (⊥ : Behavior)
  · obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    rw [hcb]
    exact hle_unfold n 0 (by simpa using hn)
  exfalso
  push Not at hex
  have hr_ne : r ≠ Completion.embed (⊥ : Behavior) := by
    intro hr
    have h0 := hex 0
    rw [hunfold, hr, Completion.bot_apply] at h0
    exact h0 rfl
  have hr_top := completed_app_top_of_strict hstrict hr_ne
  have hs_top : Completion.app s (Completion.embed (fixed SUC)) = Completion.embed TOP := by
    by_contra hs_ne
    obtain ⟨m, hm⟩ := completed_erase_eq_bot_of_ne_top hs_ne
    have hle : Completion.app L (Completion.embed (erase (m + 1))) ≤
        Completion.embed (⊥ : Behavior) := by
      rw [hunfold, Completion.app_embed]
      have h1 : Completion.app (Completion.embed SUC)
          (Completion.app L (Completion.embed (erase (m + 2)))) ≤
          Completion.embed (fixed SUC) := by
        refine (Completion.app_mono le_rfl (hL_le (m + 2))).trans ?_
        rw [Completion.app_embed, ← fixed_unfold SUC]
      exact (Completion.app_mono le_rfl (Completion.app_mono le_rfl (Completion.app_mono le_rfl h1))).trans_eq
        (by rw [hm, hstrict])
    exact hex m (le_antisymm hle (Completion.embed_bot_le _))
  have htop_le : Completion.embed TOP ≤ Completion.embed (fixed SUC) := by
    rw [← hr_top, ← hs_top]
    exact hadm _
  exact fixed_suc_ne_top (le_antisymm _root_.le_top ((Completion.embed_le_iff _ _).mp htop_le))

theorem completed_admissible_spineCallback_lt {r s : Completion}
    (h : Completion.comp r s ≤ Completion.embed I) :
    Completion.app (Completion.embed natType)
      (Completion.app (Completion.app (Completion.embed spineCallback) r) s) <
    Completion.app (Completion.embed natType)
      (Completion.app (Completion.embed aConstructor) (Completion.embed spineCallback)) := by
  obtain ⟨n, hn⟩ := completed_admissible_spineCallback_le_unfold h
  rw [Completion.app_embed, Completion.app_embed, natType_aConstructor_spineCallback]
  have h1 : Completion.app (Completion.embed natType) (Completion.embed (unfold SUC n)) =
      Completion.embed (unfold SUC n) := by
    rw [Completion.app_embed, nat_partial_closed]
  exact ((Completion.app_mono le_rfl hn).trans_eq h1).trans_lt
    (Completion.embedding.strictMono (unfold_suc_lt_fixed n))

end Hstar.Counterexamples.NatSpineSample
