module

public import Hstar.GenericABindAdequacy
import Hstar.GenericABindApproximation
import Hstar.GenericABindHeadLaws
import Hstar.AdjointPairs
import Hstar.HeadReadback
import Hstar.GenericABindPure

/-! The callback upper bound and the composition test at pure pending
arguments. The full Horn clauses also quantify over mixed contexts. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code Probe converges_applyArgs)
open Observation.Behavior

theorem callback_div_top_bound (f : Term) (xs : List Term) (h : CallbackConverges f xs) :
    Probe (.app (.app (.ofTerm f) (.ofTerm .div)) .top) (xs.map Code.ofTerm) := by
  obtain ⟨r, s, hadm, hpos⟩ := approximation f xs h
  have hr := (le_div_iff_strict r).mpr (admissible_strict hadm)
  apply (converges_applyArgs _ _).mp
  apply (converges_iff_ne_bot _).mpr
  rw [ofCode_applyArgs, List.map_map]
  change applyList (app (app (ofCode (.ofTerm f)) (ofCode (.ofTerm .div))) ⊤) _ ≠ ⊥
  simp only [← Behavior.denote_eq, Function.comp_def]
  intro hz
  have hle := applyList_mono (app_mono (app_mono
    (le_rfl : Algebra.denote f ≤ Algebra.denote f) hr) (le_top : s ≤ ⊤))
    (xs.map Algebra.denote)
  exact hpos ((hle.trans_eq hz).antisymm _root_.bot_le)

theorem compose_binder_probe_iff (xs : List Code) :
    (∃ last h, Exposes 0 (.bind (.app (.app (.code .compose) (.var 1)) (.var 0)))
      (xs.map Expr.code) last h) ↔ Probe .ident xs := by
  rw [← code_head_probe_iff .ident xs 1]
  cases xs with
  | nil =>
    have hr : Exposes 2 (.atom (.rigid 1)) [] 2 ⟨[], some (.rigid 1), []⟩ :=
      .atom (by intro i hi; cases hi)
    have hc := (retract_section_head 0 2 2 (.atom (.rigid 1)) []
      ⟨[], some (.rigid 1), []⟩).mpr hr
    have hl : ∃ last h, Exposes 0 (.bind (.app (.app (.code .compose) (.var 1)) (.var 0))) [] last h := by
      exact ⟨2, _, .bind (.app (.app (.etaCode (by decide) (.b hc))))⟩
    have hi : ∃ last h, Exposes 1 (.code .ident) [] last h :=
      ⟨2, _, .etaCode (by decide) (.i hr)⟩
    exact ⟨fun _ => hi, fun _ => hl⟩
  | cons x xs =>
    constructor
    · rintro ⟨last, h, he⟩
      cases he with
      | bind he =>
        change Exposes 1 (.app (.app (.code .compose) (.atom (.retract 0))) (.atom (.sec 0)))
          (.code x :: xs.map Expr.code) last h at he
        cases he with
        | app he =>
          cases he with
          | app he =>
            cases he with
            | b he => exact ⟨last, h, .i ((retract_section_head 0 1 last _ _ h).mp he)⟩
            | etaCode hs _ =>
              simp only [arity, List.length_cons, List.length_map] at hs
              omega
    · rintro ⟨last, h, he⟩
      cases he with
      | i he => exact ⟨last, h, .bind (.app (.app (.b ((retract_section_head 0 1 last _ _ h).mpr he))))⟩
      | etaCode hs _ => simp [arity] at hs

end Hstar.GenericABind
