module

public import Hstar.Oracle.SemisetOperations
import Hstar.Archive.PlotkinRE
import Hstar.Oracle.Strength
import Hstar.Oracle.Semi

/-! # Rejecting semisets with provably distinct alternatives

A missing equality proof gives no evidence of a clash. Use a separate
positive oracle query for inequivalence of two pure syntax trees.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior ClosedLambda PlotkinFlat
open Completion (embed)
open PartrecCompiler (encodeTerm num pairC pair_num)
open QLess (qlessTable)

local notation "TOP" => (Top.top : Behavior)

private def askDifferent (g : Behavior) : Behavior :=
  lam3 (cst g ⋆ (cst pairC ⋆ (cst encP ⋆ v1) ⋆ (cst encP ⋆ v0)) ⋆ v2)

theorem exists_different :
    ∃ d : OTerm, ∀ t u, sem (.app (.app d (.const (quote t))) (.const (quote u))) =
      QLess.verdict ((Algebra.denote t : Behavior) ≠ Algebra.denote u) := by
  have hp := (QLess.sameObservationsIndex_arith.comp Primrec.unpair).neg.allSequences
  obtain ⟨g, q, hq, hg⟩ := QLess.exists_query_of_coanalytic hp
  refine ⟨QLess.prog (askDifferent g), fun t u => ?_⟩
  let n := Nat.pair (encodeTerm t) (encodeTerm u)
  have he : (q n ∈ qlessTable) ↔ (Algebra.denote t : Behavior) ≠ Algebra.denote u := by
    rw [hq]
    simp only [n, Nat.unpair_pair, forall_const, JointOracle.sameObservationsIndex_encode,
      ne_eq, QLess.denote_eq_iff_sameObservations]
  rw [← he, ← QLess.meaning_ask_quote]
  apply OTerm.osem_eq_of_forall_interp
  intro o
  have ha : app (app (app (askDifferent g) o) (quote t)) (quote u) =
      app (app g (app (app pairC (app encP (quote t))) (app encP (quote u)))) o := by
    unfold askDifferent; beta
  simp only [QLess.prog, QLess.ask, OTerm.interp, ha, encP_quote, pair_num, hg, n]

/-- A semidecision procedure, returning identity on inequivalent spellings. -/
def different : OTerm := exists_different.choose

def mixed (s : Set Term) : Prop :=
  ∃ t ∈ s, ∃ u ∈ s, (Algebra.denote t : Behavior) ≠ Algebra.denote u

theorem detect_spec {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (binary different x x) = QLess.verdict (mixed s) := by
  classical
  rw [binary, consume_term hx]
  have he (t : Term) : sem (.app (OTerm.compTerm x different) (.const (quote t))) =
      ⨆ u ∈ s, QLess.verdict ((Algebra.denote t : Behavior) ≠ Algebra.denote u) := by
    refine (OTerm.osem_comp_apply _ _ _).trans ?_
    refine (consume_term hx _).trans ?_
    exact iSup_congr fun u => iSup_congr fun _ => exists_different.choose_spec t u
  simp only [he, QLess.verdict]
  by_cases h : mixed s
  · rw [ite_eq_left h]
    obtain ⟨t, ht, u, hu, hn⟩ := h
    refine le_antisymm (iSup_le fun v => iSup_le fun _ => iSup_le fun w => iSup_le fun _ => ?_)
      (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le u (le_iSup_of_le hu ?_))))
    · split_ifs
      · exact le_rfl
      · exact Completion.embed_bot_le _
    · rw [ite_eq_left hn]
  · rw [ite_eq_right h]
    refine le_antisymm (iSup_le fun t => iSup_le fun ht => iSup_le fun u => iSup_le fun hu => ?_)
      (Completion.embed_bot_le _)
    rw [ite_eq_right (fun hn => h ⟨t, ht, u, hu, hn⟩)]

/-- Join one round of growth with a clash test on the original input. -/
def checkBody : Behavior := lam3 (cst (Algebra.denote .j) ⋆ (v2 ⋆ v0) ⋆
  (v0 ⋆ (cst (Algebra.denote .b) ⋆ v0 ⋆ v1) ⋆ cst TOP))

def checkStep : OTerm := .app (.app (.const checkBody) step) different

open Classical in
theorem checkStep_spec {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (.app checkStep x) = if mixed s then embed TOP else pack (saturate s) := by
  have he : sem (.app checkStep x) =
      sem (.app step x) ⊔ sem (.app (binary different x x) (.const TOP)) := by
    refine Eq.trans ?_ (OTerm.osem_joinTerm _ _)
    apply OTerm.osem_eq_of_forall_interp
    intro o
    simp only [checkStep, checkBody, OTerm.interp, lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero,
      OTerm.joinTerm, binary, OTerm.compTerm]
    rfl
  rw [he, step_spec hx, sem_app, detect_spec hx,
    show sem (.const TOP) = embed TOP from OTerm.osem_const _, QLess.verdict, Completion.app_embed]
  split_ifs
  · rw [Plotkin.id_app, sup_eq_right]
    exact iSup_le fun _ => iSup_le fun _ => (Completion.embed_le_iff _ _).mpr le_top
  · rw [bot_apply, sup_eq_left]
    exact Completion.embed_bot_le _

def checked : OTerm := OTerm.closureTerm checkStep

theorem checked_isClosure : OTerm.IsClosure (QLess.approx qlessTable) checked :=
  OTerm.osem_eq_of_forall_interp fun o => TypeConstruction.isClosure_closure (OTerm.interp o checkStep)

private theorem sem_le_top (x : OTerm) : sem x ≤ embed TOP :=
  iSup_le fun _ => (Completion.embed_le_iff _ _).mpr le_top

open Classical in
theorem checked_spec {x : OTerm} {s : Set Term} (hx : sem x = pack s) :
    sem (.app checked x) = if mixed s then embed TOP else pack (saturate s) := by
  have hs := checkStep_spec hx
  have hd := QLess.directed_approx qlessTable
  have hl : sem (.app checkStep x) ≤ sem (.app checked x) :=
    (OTerm.osem_app_le hd (le_refl (sem checkStep)) (OTerm.osem_le_closure checkStep x)).trans
      (OTerm.osem_map_closure_le checkStep x)
  split_ifs with hm
  · rw [ite_eq_left hm] at hs
    exact le_antisymm (sem_le_top _) (hs.ge.trans hl)
  · rw [ite_eq_right hm] at hs
    have hn : ¬ mixed (saturate s) := by
      rintro ⟨_, ⟨t, ht, he⟩, _, ⟨u, hu, hf⟩, h⟩
      exact hm ⟨t, ht, u, hu, fun eq => h (he.trans (eq.trans hf.symm))⟩
    have hi := checkStep_spec hs
    rw [ite_eq_right hn, saturate_idem, ← hs] at hi
    have he := hx.le.trans ((pack_mono (subset_saturate _)).trans hs.ge)
    exact le_antisymm ((OTerm.osem_app_le hd (le_refl (sem checked)) he).trans
      ((OTerm.osem_V_le hd hi.le).trans hs.le)) (hs.ge.trans hl)

theorem checked_nonempty {x : OTerm} {s : Set Term} {t : Term} (hx : sem x = pack s) (ht : t ∈ s)
    (h : ¬ mixed s) : sem (.app checked x) = name (Algebra.denote t) := by
  rw [checked_spec hx, ite_eq_right h, name]
  apply congrArg pack
  ext u
  constructor
  · rintro ⟨v, hv, he⟩
    exact he.trans (by_contra fun hn => h ⟨v, hv, t, ht, hn⟩)
  · exact fun he => ⟨t, ht, he⟩

end Hstar.Semiset
