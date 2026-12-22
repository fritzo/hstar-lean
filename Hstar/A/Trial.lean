module

import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
public import Hstar.A.Eventual
public import Hstar.FiniteShape
import Hstar.FiniteCastSample
public import Hstar.TestableNat
import Hstar.RecursiveSample

/-!
# A finite SKJ program for bounded trials of A

Both inputs are Church numerals. Width counts widenings of the identity
pair. Depth bounds the unfolding of A inside every forwarding check.
-/

@[expose] public section

namespace Hstar.ATrial

open Observation (Behavior Completion)
open Observation.Behavior ASimpleIdentity Filter TypeConstruction

local infixl:70 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t
local notation "I" => (Algebra.denote Term.identity : Behavior)

private theorem binary_apply (e : Expr (Fin 2)) (x y : Behavior) :
    app (app (Algebra.denote e.bindAll) x) y =
      Algebra.eval (Fin.cases y (Fin.cases x Fin.elim0)) e := by
  have h := Expr.bindAll_apply e (Fin.cases y (Fin.cases x Fin.elim0))
  exact h

/-- S (K S) K. -/
def compose : Term := .app (.app .s (.app .k .s)) .k

theorem compose_denote : (Algebra.denote compose : Behavior) = Algebra.denote .b := by
  apply Algebra.ext
  intro f
  apply Algebra.ext
  intro g
  apply Algebra.ext
  intro x
  open scoped Algebra in
    change Algebra.denote .s ⬝ (Algebra.denote .k ⬝ Algebra.denote .s) ⬝
      Algebra.denote .k ⬝ f ⬝ g ⬝ x = _
  simp only [Algebra.s_apply, Algebra.k_apply, Algebra.b_apply]

/-- Binary construction of Church numerals. Double by passing f composed
with itself to the smaller numeral. Each bit uses that numeral only once. -/
def count (n : Nat) : Term :=
  if n = 0 then .app .k .identity else
    let square := Term.app (.app .s compose) .identity
    let twice := Term.app (.app compose (count (n / 2))) square
    if n % 2 = 0 then twice else .app (.app .s compose) twice
termination_by n
decreasing_by omega

private theorem twice_apply (u : Term) (f : Behavior) :
    app (Algebra.denote (.app (.app compose u) (.app (.app .s compose) .identity))) f =
      app (Algebra.denote u) (Algebra.comp f f) := by
  let sq : Behavior := app (app (Algebra.denote .s) (Algebra.denote compose)) I
  have he : app sq f = Algebra.comp f f := by
    have h : app sq f = app (app (Algebra.denote compose) f) (app I f) :=
      Algebra.s_apply (Algebra.denote compose) I f
    rw [h, compose_denote, Behavior.identity_apply]
    rfl
  change app (app (app (Algebra.denote compose) (Algebra.denote u)) sq) f = _
  rw [compose_denote]
  exact (Algebra.b_apply (Algebra.denote u) sq f).trans (congrArg (app (Algebra.denote u)) he)

private theorem succ_apply (u : Term) (f x : Behavior) :
    app (app (Algebra.denote (.app (.app .s compose) u)) f) x =
      app f (app (app (Algebra.denote u) f) x) := by
  change app (app (app (app (Algebra.denote .s) (Algebra.denote compose)) (Algebra.denote u)) f) x = _
  rw [compose_denote]
  exact (congrArg (fun y => app y x) (Algebra.s_apply (Algebra.denote .b) (Algebra.denote u) f)).trans
    (Algebra.b_apply _ _ _)

theorem count_apply (n : Nat) (f x : Behavior) :
    app (app (Algebra.denote (count n)) f) x = (app f)^[n] x := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [count]
    split
    · subst n
      exact (congrArg (fun y => app y x) (k_apply I f)).trans (Behavior.identity_apply x)
    have h := ih (n / 2) (by omega) (Algebra.comp f f)
    have he : app (Algebra.comp f f) = (app f)^[2] := by
      funext y
      exact Behavior.comp_apply f f y
    rw [he, ← Function.iterate_mul] at h
    split
    · rw [twice_apply, h, show 2 * (n / 2) = n by omega]
    · rw [succ_apply, twice_apply, h, ← Function.iterate_succ_apply' (app f),
        show (2 * (n / 2)).succ = n by omega]

def buildBody : Expr (Fin 2) :=
  .var 1 @@ (tm[.continuation] @@ (tm[ASimple.widenTerm] @@ .var 0)) @@
    (tm[.pair] @@ tm[.identity] @@ tm[.identity])

def build : Term := buildBody.bindAll

def trialBody : Expr (Fin 2) :=
  tm[build] @@ .var 1 @@ (.var 0 @@ tm[operatorTerm] @@ tm[.bottom])

/-- One closed program taking width first and depth second. -/
def program : Term := trialBody.bindAll

def trial (w d : Nat) : Term := .app (.app program (count w)) (count d)

theorem build_apply (w : Nat) (a : Behavior) :
    app (app (Algebra.denote build) (Algebra.denote (count w))) a =
      Algebra.pair (retract a w) (idSec w) := by
  let step := evalAt (app (Algebra.denote ASimple.widenTerm) a)
  have h : app (app (Algebra.denote build) (Algebra.denote (count w))) a =
      app (app (Algebra.denote (count w)) step) (Algebra.pair I I) :=
    binary_apply buildBody (Algebra.denote (count w)) a
  rw [h, count_apply]
  clear h
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [Function.iterate_succ_apply', ih, show step = evalAt _ from rfl, evalAt_apply,
      Behavior.pair_apply, ASimple.widen_apply]
    rfl

theorem trial_apply (w d : Nat) :
    (Algebra.denote (trial w d) : Behavior) =
      app (app (Algebra.denote build) (Algebra.denote (count w))) (unfold operator d) := by
  have h : (Algebra.denote (trial w d) : Behavior) =
      app (app (Algebra.denote build) (Algebra.denote (count w)))
        (app (app (Algebra.denote (count d)) operator) (Algebra.denote .bottom)) :=
    binary_apply trialBody (Algebra.denote (count w)) (Algebra.denote (count d))
  rw [h, count_apply, denote_bottom]
  clear h
  congr 1
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem trial_denote (w d : Nat) :
    (Algebra.denote (trial w d) : Behavior) =
      Algebra.pair (retract (unfold operator d) w) (idSec w) := by
  rw [trial_apply, build_apply]

theorem trial_le (w d : Nat) : (Algebra.denote (trial w d) : Behavior) ≤ aConstructor := by
  rw [trial_apply]
  refine (app_mono le_rfl (unfold_le_fixed operator d)).trans ?_
  rw [build_apply]
  exact (pair_le_fixed w).trans_eq aConstructor_eq_fixed.symm

theorem trial_exact (w d : Nat) :
    Algebra.comp (retract (unfold operator d) w) (idSec w) = I :=
  retract_exact_of_le ((unfold_le_fixed operator d).trans_eq aConstructor_eq_fixed.symm) w

private theorem depth_mono (w : Nat) :
    Monotone (fun d => (Algebra.denote (trial w d) : Behavior)) := by
  apply monotone_nat_of_le_succ
  intro d
  simp only [trial_apply]
  apply app_mono le_rfl
  induction d with
  | zero => exact _root_.bot_le
  | succ _ ih => exact app_mono le_rfl ih

/-- At fixed width the depth approximation works in arbitrary contexts. -/
theorem depth_iff (w : Nat) (g z : Behavior) :
    app g (widthPair w) ≤ z ↔ ∀ d, app g (Algebra.denote (trial w d)) ≤ z := by
  have he := PlotkinFlat.app_fixed_le_iff
    (Algebra.comp g (app (Algebra.denote build) (Algebra.denote (count w)))) operator z
  simp only [Behavior.comp_apply, ← trial_apply] at he
  rwa [build_apply, ← aConstructor_eq_fixed] at he

theorem eventually_depth (w : Nat) (g z : Behavior) :
    ∀ᶠ d in atTop, app g (Algebra.denote (trial w d)) ≤ z ↔ app g (widthPair w) ≤ z := by
  by_cases h : app g (widthPair w) ≤ z
  · exact Eventually.of_forall fun d => ⟨fun _ => h, fun _ => (depth_iff _ _ _).mp h d⟩
  obtain ⟨d, hd⟩ := not_forall.mp (mt (depth_iff w g z).mpr h)
  exact eventually_atTop.mpr ⟨d, fun _ he =>
    ⟨fun e => (hd ((app_mono le_rfl (depth_mono w he)).trans e)).elim, fun e => (h e).elim⟩⟩

/-- Width is chosen first. The necessary depth can depend on the width. -/
theorem eventually_cast (s : FiniteShape) (f : Behavior) :
    ∀ᶠ b in atTop, ∀ᶠ d in atTop,
      app s.cast (app (Algebra.denote (trial (sampleWidth b) d)) f) =
        app s.cast (app aConstructor f) := by
  obtain ⟨ys, _, hr⟩ := s.sound.range
  refine (s.eventually_sample f).mono fun b hb => ?_
  let g := Algebra.comp s.cast (evalAt f)
  have he (x) : app g x = app s.cast (app x f) := by
    rw [show g = Algebra.comp _ _ from rfl, Behavior.comp_apply, evalAt_apply]
  have hc : ∀ᶠ d in atTop, ∀ y ∈ ys,
      app g (Algebra.denote (trial (sampleWidth b) d)) ≤ y ↔ app g (widthPair (sampleWidth b)) ≤ y :=
    (eventually_all_finset ys).mpr fun _ _ => eventually_depth _ _ _
  refine hc.mono fun d hd => le_antisymm (app_mono le_rfl (app_mono (trial_le _ _) le_rfl)) ?_
  rw [← hb, samplePair, ← he]
  exact (hd _ (hr _)).mp (he _).le

theorem shared_trial (qs : Finset (FiniteShape × Behavior)) :
    ∃ w d, ∀ q ∈ qs,
      app q.1.cast (app (Algebra.denote (trial w d)) q.2) = app q.1.cast (app aConstructor q.2) := by
  have h : ∀ᶠ b in atTop, ∀ q ∈ qs, ∀ᶠ d in atTop,
      app q.1.cast (app (Algebra.denote (trial (sampleWidth b) d)) q.2) =
        app q.1.cast (app aConstructor q.2) :=
    (eventually_all_finset qs).mpr fun _ _ => eventually_cast _ _
  obtain ⟨b, hb⟩ := h.exists
  exact ⟨sampleWidth b, ((eventually_all_finset qs).mpr hb).exists⟩

theorem comparison (s : FiniteShape) (f g z : Behavior) :
    app g (app s.cast (app aConstructor f)) ≤ z ↔
      ∀ w d, app g (app s.cast (app (Algebra.denote (trial w d)) f)) ≤ z := by
  constructor
  · intro h w d
    exact (app_mono le_rfl (app_mono le_rfl (app_mono (trial_le w d) le_rfl))).trans h
  intro h
  obtain ⟨b, hb⟩ := (eventually_cast s f).exists
  obtain ⟨d, hd⟩ := hb.exists
  rw [← hd]
  exact h _ _

theorem nat_comparison (f g z : Behavior) :
    app g (app TestingLogic.Testable.natType (app aConstructor f)) ≤ z ↔
      ∀ w d, app g (app TestingLogic.Testable.natType (app (Algebra.denote (trial w d)) f)) ≤ z := by
  constructor
  · intro h w d
    exact (app_mono le_rfl (app_mono le_rfl (app_mono (trial_le w d) le_rfl))).trans h
  intro h
  obtain ⟨b, hb⟩ := (natType_eventually_comparison f g z).exists
  apply hb.mp
  have hd := depth_iff (sampleWidth b)
    (Algebra.comp g (Algebra.comp TestingLogic.Testable.natType (evalAt f))) z
  simp only [Behavior.comp_apply, evalAt_apply] at hd
  exact hd.mpr (h _)

/-- The trials generate the specified supremum in the completion. -/
theorem A_eq_iSup_trial :
    Completion.A = ⨆ w, ⨆ d, Completion.embed (Algebra.denote (trial w d)) := by
  apply le_antisymm
  · rw [A_eq_iSup_widthPair]
    refine iSup_le fun w => le_trans ?_ (le_iSup
      (fun n => ⨆ d, Completion.embed (Algebra.denote (trial n d))) w)
    intro args ha
    have hn := (trace_iff_applyList_ne_bot _ _).mp
      (show args ∈ (widthPair w).traces from ha)
    have he := depth_iff w (stackMap (args.map ofCode)) ⊥
    simp only [stackMap_apply, le_bot_iff] at he
    obtain ⟨d, hd⟩ := not_forall.mp (mt he.mpr hn)
    exact (le_iSup (fun d => Completion.embed (Algebra.denote (trial w d))) d)
      ((trace_iff_applyList_ne_bot _ _).mpr hd)
  · refine iSup_le fun w => iSup_le fun d => ?_
    exact ((Completion.embed_le_iff _ _).mpr (trial_le w d)).trans_eq Completion.aConstructor_eq_A

end Hstar.ATrial
