module

public import Hstar.Oracle.ExtCode
import Hstar.Oracle.QLessArithmetic

/-! # Obstructions to global normalization and flat code closures -/

@[expose] public noncomputable section

namespace Hstar.JointOracle

open Observation Observation.Behavior Quoting PlotkinFlat ClosedLambda
open Completion (embed)

local notation "TOP" => (Top.top : Behavior)

/-- A strict function returning the requested payload on every syntax tree. -/
private def payload (v : Behavior) : Behavior := lam1 (cst force ⋆ v0 ⋆ (cst kB ⋆ cst v))

private theorem payload_apply (v x : Behavior) :
    app (payload v) x = app (app force x) (app kB v) := by unfold payload; beta

/-- Only the first leaf test receives a positive answer. The answer
substitutes a strict function for the usual identity. -/
private def fake (v : Behavior) : Behavior :=
  lam4 (v3 ⋆ (cst (konst 2 (payload v))) ⋆ cst ⊥)

private theorem fake_case (v s k j a : Behavior) :
    caseOf (fake v) s k j a = app (app s (konst 2 (payload v))) ⊥ := by
  unfold caseOf fake; beta

private theorem fake_eq (v : Behavior) (t : Term) :
    app (app eqC (quote t)) (fake v) = if t = .s then payload v else ⊥ := by
  rw [eqC_apply, beqC_unfold]
  cases t with
  | s => rw [case_s, isS_apply, fake_case, kB_apply]; simp
  | k => rw [case_k, isK_apply, fake_case, falseSelector_apply]; simp [bot_apply]
  | j => rw [case_j, isJ_apply, fake_case, falseSelector_apply]; simp [bot_apply]
  | app => rw [case_app, eqApp_apply, fake_case, falseSelector_apply]; simp [bot_apply]

private theorem fake_CODE (v : Behavior) : app CODE (fake v) = fake v := by
  apply CODE_eq_of_CODE1
  rw [CODE1_apply, sup_eq_left, clash_le_iff]
  intro c d
  by_cases h : c = d
  · subst d
    rw [clashBody_diag]
    exact bot_le
  rw [clashBody_apply, beq_quote, fake_eq, fake_eq]
  simp only [h, decide_false, boolB_false, Plotkin.id_app]
  by_cases hc : c = .s
  · have hd : d ≠ .s := fun he => h (hc.trans he.symm)
    simp [hc, hd, bot_apply, payload_apply, force_bot]
  · simp [hc, bot_apply]

private theorem fake_atom (v : Behavior) (t : Term) :
    app (Norm.normAtom t) (fake v) = if t = .s then v else ⊥ := by
  rw [Norm.normAtom_apply, fake_CODE, fake_eq]
  split_ifs
  · rw [payload_apply, QUOTE, force_quote, kB_apply]
  · rw [bot_apply]

/-- Even restricted to fixed points of the free code cast, normalization
can return every embedded behavior. -/
theorem norm_surjective_on_CODE (v : Behavior) :
    ∃ x : Behavior, app CODE x = x ∧ meaning (norm (.const x)) = embed v := by
  refine ⟨fake v, fake_CODE v, (meaning_right (Norm.NORM _)).trans ?_⟩
  apply le_antisymm
  · refine iSup_le fun G => (Completion.embed_le_iff _ _).mpr ?_
    change app (Norm.approx G) (fake v) ≤ v
    rw [Norm.approx_apply]
    refine Finset.sup_le fun t _ => ?_
    rw [fake_atom]
    split_ifs <;> simp
  · refine le_iSup_of_le ({Term.s} : Finset Term) ?_
    change embed v ≤ embed (app (Norm.approx {Term.s}) (fake v))
    simp [Norm.approx, fake_atom]

/-- A fixed point of both casts invisible to every syntax test. -/
private def blind := konst 4 falseSelector

private theorem blind_eq (t : Term) : app (app eqC (quote t)) blind = ⊥ := by
  rw [eq_uniform (Z := falseSelector) (fun _ _ _ _ => by simp [blind]), falseSelector_apply]

private theorem blind_CODE : app CODE blind = blind := by
  apply CODE_eq_of_CODE1
  rw [CODE1_apply, clash_uniform (Z := falseSelector) (fun _ _ _ _ => by simp [blind]),
    falseSelector_apply, bot_apply, sup_bot_eq]

private theorem blind_norm : meaning (norm (.const blind)) = embed ⊥ := by
  refine (meaning_right (Norm.NORM _)).trans ?_
  apply le_antisymm _ (Completion.embed_bot_le _)
  refine iSup_le fun G => (Completion.embed_le_iff _ _).mpr ?_
  change app (Norm.approx G) blind ≤ ⊥
  rw [Norm.approx_apply]
  refine Finset.sup_le fun t _ => ?_
  rw [Norm.normAtom_apply, blind_CODE, blind_eq, bot_apply]

private theorem blind_EXTCODE : meaning (.app EXTCODE (.const blind)) = embed blind := by
  have hc : meaning (.app (.const CODE) (.const blind)) = embed blind :=
    (OTerm.osem_app_const_const _ _).trans (congrArg embed blind_CODE)
  refine Eq.trans ((EXTCODE_fixed_iff _).mpr ⟨hc.trans (OTerm.osem_const _).symm, ?_⟩)
    (OTerm.osem_const _)
  rw [quotedClash, meaning_qless_of_eq (meaning_join_of_eq hc blind_norm) (OTerm.osem_const _),
    sup_bot_eq, QLess.QLESS, QLess.meaning_ask]
  refine le_trans ?_ (OTerm.osem_const (X := approx) blind).ge
  refine iSup_le fun F => (Completion.embed_le_iff _ _).mpr ?_
  rw [QLess.oracle_apply]
  refine Finset.sup_le fun p _ => ?_
  rw [QLess.atom_apply, blind_CODE, blind_eq, bot_apply, QLess.rawSemi_bot]
  exact bot_le

private theorem blind_ne_bot : blind ≠ ⊥ := by
  intro h
  have he := congrArg (fun x => app (app (caseOf x ⊥ ⊥ ⊥ ⊥) ⊥) TOP) h
  simp only [case_bot, bot_apply] at he
  simp only [caseOf, blind, konst_succ_apply, konst_zero, falseSelector_apply] at he
  exact Behavior.bot_ne_top he.symm

theorem extra_EXTCODE_inhabitant :
    ∃ x : Behavior, app CODE x = x ∧ meaning (.app EXTCODE (.const x)) = embed x ∧
      x ≠ ⊥ ∧ x ≠ TOP ∧ ∀ t, x ≠ quote t := by
  refine ⟨blind, blind_CODE, blind_EXTCODE, blind_ne_bot, ?_, ?_⟩
  · intro h
    have he := blind_eq .s
    rw [h, eq_top] at he
    exact Behavior.bot_ne_top he.symm
  · intro t h
    have he := blind_eq t
    rw [h, eq_quote, ite_eq_left rfl] at he
    exact Plotkin.idB_ne_bot he

theorem not_norm_after_EXTCODE :
    ∃ x : OTerm, meaning (norm (.app EXTCODE x)) ≠ meaning (.app EXTCODE x) := by
  refine ⟨.const blind, fun h => blind_ne_bot ?_⟩
  have hn : meaning (norm (.app EXTCODE (.const blind))) = embed ⊥ :=
    (OTerm.osem_app_congr directed_approx rfl
      (blind_EXTCODE.trans (OTerm.osem_const _).symm)).trans blind_norm
  exact le_bot_iff.mp ((Completion.embed_le_iff _ _).mp
    (blind_EXTCODE.symm.trans (h.symm.trans hn)).le)

theorem not_norm_idempotent :
    ∃ x : Behavior, app CODE x = x ∧ meaning (norm (norm (.const x))) ≠ meaning (norm (.const x)) := by
  obtain ⟨x, hx, h⟩ := norm_surjective_on_CODE blind
  refine ⟨x, hx, fun he => blind_ne_bot ?_⟩
  have hn : meaning (norm (norm (.const x))) = embed ⊥ :=
    (OTerm.osem_app_congr directed_approx rfl (h.trans (OTerm.osem_const _).symm)).trans blind_norm
  exact le_bot_iff.mp ((Completion.embed_le_iff _ _).mp (h.symm.trans (he.symm.trans hn)).le)

theorem not_EXTCODE_after_norm :
    ∃ x : Behavior, app CODE x = x ∧
      meaning (.app EXTCODE (norm (.const x))) ≠ meaning (norm (.const x)) := by
  obtain ⟨t, _, ht⟩ := noncanonical_bot
  obtain ⟨x, hx, h⟩ := norm_surjective_on_CODE (quote t)
  refine ⟨x, hx, fun he => not_top_le_quote t ?_⟩
  have hu : meaning (.app EXTCODE (norm (.const x))) = embed TOP :=
    (OTerm.osem_app_congr directed_approx rfl (h.trans (OTerm.osem_const _).symm)).trans
      (EXTCODE_noncanonical ht)
  exact (Completion.embed_le_iff _ _).mp (hu.symm.trans (he.trans h)).le

theorem not_norm_type :
    meaning (.app (OTerm.arrowTerm (.const CODE) EXTCODE) .oracleRight) ≠ meaning .oracleRight := by
  intro h
  obtain ⟨x, _, hx⟩ := not_EXTCODE_after_norm
  apply hx
  have he := OTerm.osem_app_congr directed_approx h (rfl : meaning (.const x) = _)
  rw [OTerm.osem_arrow_apply] at he
  exact (OTerm.osem_app_congr directed_approx rfl (meaning_norm_CODE _).symm).trans he

/-! ## An obstruction independent of the normalization algorithm -/

private theorem another_app (b : Behavior) :
    ∃ a : Behavior, a ≠ b ∧ ∃ t u, representative a = .app t u := by
  classical
  have hi : Function.Injective QLess.decodeSyntax :=
    Function.LeftInverse.injective QLess.encode_decodeSyntax
  let _ : Infinite Behavior := Infinite.of_injective _ (quote_injective.comp hi)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (show Finset Behavior from
    {b, Algebra.denote .s, Algebra.denote .k, Algebra.denote .j})
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  refine ⟨a, ha.1, ?_⟩
  have he := (denote_representative a).symm
  cases hr : representative a <;> rw [hr] at he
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
distinct canonical codes. Its cast still lies below both. -/
theorem extra_fixed_of_fixes_QUOTE {c : OTerm} (hc : OTerm.IsClosure approx c)
    (hq : ∀ a, meaning (.app c (quoted a)) = embed (QUOTE a)) :
    ∃ x : OTerm, meaning (.app c x) = meaning x ∧ meaning x ≠ embed ⊥ ∧
      meaning x ≠ embed TOP ∧ ∀ t, meaning x ≠ embed (quote t) := by
  let x := OTerm.app c (.const partialApp)
  have lower : embed partialApp ≤ meaning x :=
    (OTerm.osem_const partialApp).ge.trans (OTerm.osem_extensive_of_closure directed_approx hc _)
  have upper {a : Behavior} (h : ∃ t u, representative a = .app t u) :
      meaning x ≤ embed (QUOTE a) := by
    refine le_trans ?_ (hq a).le
    apply OTerm.osem_app_le directed_approx le_rfl
    obtain ⟨t, u, he⟩ := h
    rw [quoted, OTerm.osem_const, OTerm.osem_const, Completion.embed_le_iff, QUOTE, he]
    exact app_mono (app_mono le_rfl bot_le) bot_le
  obtain ⟨a, _, ha⟩ := another_app ⊥
  obtain ⟨b, hba, hb⟩ := another_app a
  refine ⟨x, OTerm.osem_idempotent_of_closure directed_approx hc _, ?_, ?_, ?_⟩
  · intro h
    exact partialApp_ne_bot (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp (lower.trans h.le)))
  · intro h
    exact not_top_le_QUOTE a ((Completion.embed_le_iff _ _).mp (h.ge.trans (upper ha)))
  · intro t h
    have he {v : Behavior} (hv : ∃ r u, representative v = .app r u) : t = representative v :=
      (quote_le_quote_iff _ _).mp ((Completion.embed_le_iff _ _).mp (h.ge.trans (upper hv)))
    exact hba (representative_injective ((he hb).symm.trans (he ha)))

end Hstar.JointOracle
