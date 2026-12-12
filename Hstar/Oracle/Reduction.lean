module

public import Hstar.Oracle.CompletedTypes
import Hstar.Archive.PlotkinRE
import Hstar.Oracle.CompletedApplication
public import Hstar.Oracle.Joint
import Hstar.Oracle.Semi
import Hstar.Oracle.Strength

/-! # Eliminating normalization from joint oracle programs -/

@[expose] public noncomputable section

namespace Hstar

open Observation Observation.Behavior ClosedLambda PlotkinFlat Quoting
open PartrecCompiler (encodeTerm num pairC pair_num)
open Completion (embed)

/-- Enumeration also gives the exact supremum in the trace completion. -/
theorem PlotkinFlat.embed_each (f : Behavior) :
    embed (app each f) = ⨆ t, embed (app f (quote t)) := by
  apply le_antisymm
  · have h (l : List Term) : embed (joinOver l f) ≤ ⨆ t, embed (app f (quote t)) := by
      induction l with
      | nil => exact Completion.embed_bot_le _
      | cons t l ih => exact (Completion.embed_sup_le_iff _ _ _).mpr ⟨le_iSup (fun u => embed (app f (quote u))) t, ih⟩
    intro args ha
    have hf : ofCode f.out = f := Quotient.out_eq _
    change args ∈ (app each f).traces at ha
    rw [← hf, mem_traces_app, each, traces_fixed] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    rw [← mem_traces_app, hf, unfold_each] at hn
    exact h _ hn
  · exact iSup_le fun t => (Completion.embed_le_iff _ _).mpr (le_each f t)

namespace JointOracle

open QLess (qlessTable oracle)

private def index (t u : Term) := Nat.pair (encodeTerm t) (encodeTerm u)

private theorem exists_guard :
    ∃ (g : Behavior) (q : Nat → Term × Term),
      (∀ t u, q (index t u) ∈ qlessTable ↔ representative (Algebra.denote t) = u) ∧
      ∀ n o, app (app g (num n)) o = app (app o (quote (q n).1)) (quote (q n).2) := by
  have h := (QLess.representativeIndex_arith.comp Primrec.unpair).allSequences
  obtain ⟨g, q, hq, hg⟩ := QLess.exists_query_of_coanalytic h
  refine ⟨g, q, fun t u => ?_, hg⟩
  rw [hq, index, Nat.unpair_pair]
  simp only [forall_const, representativeIndex_encode]

/-- Guard the entire row, including its test on the eventual input. -/
private def row (g : Behavior) : Behavior := lam3 (
  cst g ⋆ (cst pairC ⋆ (cst encP ⋆ v1) ⋆ (cst encP ⋆ v0)) ⋆ v2 ⋆
    (cst normBuilder ⋆ v1 ⋆ v0))

private def rows (g : Behavior) := lam2 (cst each ⋆ (cst (row g) ⋆ v1 ⋆ v0))

private def table (g : Behavior) := lam1 (cst each ⋆ (cst (rows g) ⋆ v0))

private theorem embed_table (g o : Behavior) :
    embed (app (table g) o) =
      ⨆ t, ⨆ u, embed (app (app (app (row g) o) (quote t)) (quote u)) := by
  have ht : app (table g) o = app each (app (rows g) o) := by unfold table; beta
  have hr (x : Behavior) : app (app (rows g) o) x = app each (app (app (row g) o) x) := by
    unfold rows; beta
  simp only [ht, embed_each, hr]

private theorem builder (t : Term) :
    app (app normBuilder (quote t)) (QUOTE (Algebra.denote t)) = Norm.normAtom t := by
  apply Behavior.ext
  intro c
  rw [Norm.normAtom_apply, normBuilder]
  beta

theorem exists_table :
    ∃ t : OTerm, QLess.meaning qlessTable t = Norm.meaning .oracle := by
  obtain ⟨g, q, hq, hg⟩ := exists_guard
  have hr (F : QLess.Sub qlessTable) (t u : Term) :
      app (app (app (row g) (oracle F.1)) (quote t)) (quote u) =
        if q (index t u) ∈ F.1 then Norm.normAtom t else ⊥ := by
    have he : app (app (app (row g) (oracle F.1)) (quote t)) (quote u) =
        app (app (app g (app (app pairC (app encP (quote t))) (app encP (quote u)))) (oracle F.1))
          (app (app normBuilder (quote t)) (quote u)) := by unfold row; beta
    rw [he, encP_quote, encP_quote, pair_num, hg, QLess.oracle_quote, Prod.mk.eta]
    unfold index
    split_ifs with hm
    · rw [Plotkin.id_app, ← (hq t u).mp (F.2 hm), ← QUOTE, builder]
    · rw [bot_apply]
  refine ⟨QLess.prog (table g), ?_⟩
  change (⨆ F : QLess.Sub qlessTable, embed (app (table g) (oracle F.1))) =
    ⨆ G, embed (Norm.approx G)
  simp only [embed_table, hr]
  apply le_antisymm
  · refine iSup_le fun F => iSup_le fun t => iSup_le fun u => ?_
    split_ifs
    · exact le_trans (by simp [Norm.approx]) (le_iSup (fun G => embed (Norm.approx G)) {t})
    · exact Completion.embed_bot_le _
  · refine iSup_le fun G => ?_
    induction G using Finset.induction_on with
    | empty => exact Completion.embed_bot_le _
    | insert t G _ ih =>
      rw [Norm.approx, Finset.sup_insert, Completion.embed_sup_le_iff]
      refine ⟨?_, ih⟩
      let u := representative (Algebra.denote t)
      let F : QLess.Sub qlessTable := ⟨{q (index t u)}, by
        simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using (hq t u).mpr rfl⟩
      refine le_iSup_of_le F (le_iSup_of_le t (le_iSup_of_le u ?_))
      rw [ite_eq_left (show q (index t u) ∈ F.1 from Finset.mem_singleton_self _)]

/-- A finite comparison program chosen from the representative graph construction. -/
def normFromQLess : OTerm := exists_table.choose

theorem meaning_normFromQLess :
    QLess.meaning qlessTable normFromQLess = Norm.meaning .oracle :=
  exists_table.choose_spec

theorem meaning_normFromQLess_app (c : Behavior) :
    QLess.meaning qlessTable (.app normFromQLess (.const c)) = Norm.meaning (Norm.NORM c) := by
  unfold QLess.meaning Norm.meaning Norm.NORM
  rw [← Completion.app_osem (QLess.directed_approx _), ← Completion.app_osem Norm.directed_approx,
    OTerm.osem_const, OTerm.osem_const]
  exact congrArg (fun f => Completion.app f (embed c)) meaning_normFromQLess


/-- Substitute a pair built using just the comparison oracle. -/
def translate := OTerm.replaceOracle (OTerm.pairTerm .oracle normFromQLess)

private theorem translate_oracle :
    QLess.meaning qlessTable (translate .oracle) = meaning .oracle := by
  have he : meaning .oracle = meaning (OTerm.pairTerm .oracleLeft .oracleRight) := by
    unfold meaning OTerm.osem
    apply iSup_congr
    intro i
    change embed (Algebra.pair _ _) = embed (Algebra.pair (OTerm.interp (approx i) .oracleLeft)
      (OTerm.interp (approx i) .oracleRight))
    rw [approx, OTerm.pairApprox, OTerm.interp_oracleLeft, OTerm.interp_oracleRight]
  rw [he]
  change QLess.meaning qlessTable (OTerm.pairTerm .oracle normFromQLess) = _
  unfold OTerm.pairTerm QLess.meaning meaning
  simp only [← Completion.app_osem (QLess.directed_approx _), ← Completion.app_osem directed_approx,
    OTerm.osem_const]
  exact congrArg₂ Completion.app (congrArg _ (meaning_left .oracle).symm)
    (meaning_normFromQLess.trans (meaning_right .oracle).symm)

theorem meaning_translate (t : OTerm) :
    QLess.meaning qlessTable (translate t) = meaning t := by
  induction t with
  | oracle => exact translate_oracle
  | const b => simp only [translate, OTerm.replaceOracle, QLess.meaning, meaning, OTerm.osem_const]
  | app f x hf hx =>
    change QLess.meaning qlessTable (.app (translate f) (translate x)) = _
    unfold QLess.meaning meaning
    rw [← Completion.app_osem (QLess.directed_approx _), ← Completion.app_osem directed_approx]
    exact congrArg₂ Completion.app hf hx

end JointOracle

end Hstar
