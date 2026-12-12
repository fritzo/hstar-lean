module

public import Hstar.Oracle.CompletedGenerators
import Hstar.Oracle.QLessArithmetic

/-! # A shared partial application prevents flat free-code closures -/

@[expose] public noncomputable section

namespace Hstar.Quoting

open Observation Observation.Behavior Quoting PlotkinFlat ClosedLambda
open Completion (embed)

local notation "TOP" => (Top.top : Behavior)

private theorem another_app (b : Behavior) :
    ∃ a : Behavior, a ≠ b ∧ ∃ t u, termOf a = .app t u := by
  classical
  have hi : Function.Injective QLess.decodeSyntax :=
    Function.LeftInverse.injective QLess.encode_decodeSyntax
  let _ : Infinite Behavior := Infinite.of_injective _ (quote_injective.comp hi)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (show Finset Behavior from
    {b, Algebra.denote .s, Algebra.denote .k, Algebra.denote .j})
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a, ha.1, ?_⟩
  have he := (denote_termOf a).symm
  cases hr : termOf a <;> rw [hr] at he
  case s => exact (ha.2.1 he).elim
  case k => exact (ha.2.2.1 he).elim
  case j => exact (ha.2.2.2 he).elim
  case app t u => exact ⟨t, u, rfl⟩

private def partialApp := app (app qApp ⊥) ⊥

private theorem partialApp_ne_bot : partialApp ≠ ⊥ := by
  have he : partialApp = app kB (app kB (app kB (app (app tup ⊥) ⊥))) := by
    unfold partialApp qApp; beta
  have ht : app (app (app tup ⊥) ⊥) TOP = app (app TOP ⊥) ⊥ := by unfold tup; beta
  intro h
  have hc := congrArg (fun x => caseOf x ⊥ ⊥ ⊥ TOP) h
  rw [case_bot, he, caseOf, kB_apply, kB_apply, kB_apply, ht, top_apply, top_apply] at hc
  exact Behavior.bot_ne_top hc.symm

/-- The application node with two missing children lies below two
distinct chosen free codes. Its cast still lies below both. -/
theorem extra_fixed_of_fixes_QUOTE {ι : Sort*} [Nonempty ι] {X : ι → Behavior}
    (hd : Directed (· ≤ ·) X) {c : OTerm} (hc : OTerm.IsClosure X c)
    (hq : ∀ a, OTerm.osem X (.app c (.const (QUOTE a))) = embed (QUOTE a)) :
    ∃ x : OTerm, OTerm.osem X (.app c x) = OTerm.osem X x ∧ OTerm.osem X x ≠ embed ⊥ ∧
      OTerm.osem X x ≠ embed TOP ∧ ∀ t, OTerm.osem X x ≠ embed (quote t) := by
  let x := OTerm.app c (.const partialApp)
  have lower : embed partialApp ≤ OTerm.osem X x :=
    (OTerm.osem_const partialApp).ge.trans (OTerm.osem_extensive_of_closure hd hc _)
  have upper {a : Behavior} (h : ∃ t u, termOf a = .app t u) :
      OTerm.osem X x ≤ embed (QUOTE a) := by
    refine le_trans ?_ (hq a).le
    apply OTerm.osem_app_le hd le_rfl
    obtain ⟨t, u, he⟩ := h
    rw [OTerm.osem_const, OTerm.osem_const, Completion.embed_le_iff, QUOTE, he]
    exact app_mono (app_mono le_rfl bot_le) bot_le
  obtain ⟨a, _, ha⟩ := another_app ⊥
  obtain ⟨b, hba, hb⟩ := another_app a
  refine ⟨x, OTerm.osem_idempotent_of_closure hd hc _, ?_, ?_, ?_⟩
  · intro h
    exact partialApp_ne_bot (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp (lower.trans h.le)))
  · intro h
    exact not_top_le_QUOTE a ((Completion.embed_le_iff _ _).mp (h.ge.trans (upper ha)))
  · intro t h
    have he {v : Behavior} (hv : ∃ r u, termOf v = .app r u) : t = termOf v :=
      (quote_le_quote_iff _ _).mp ((Completion.embed_le_iff _ _).mp (h.ge.trans (upper hv)))
    exact hba (termOf_injective ((he hb).symm.trans (he ha)))

end Hstar.Quoting
