module

public import Hstar.Oracle.QLessTrees

/-!
# Boolean predicates computed by the comparison oracle

Two complementary accessibility problems give a Boolean program. In the
other direction, a total Boolean program reduces each of its two outcomes
to membership in the comparison table. These are the two reductions used
to identify its Boolean predicates with the hyperarithmetical predicates.
-/

@[expose] public noncomputable section

namespace Hstar.QLess.Trees

open Observation Observation.Behavior ClosedLambda
open Hstar.PartrecCompiler (num numTerm denote_numTerm encodeTerm primrec_encodeNum compile compile_spec
  natCode_val_some)
open Hstar.Plotkin (id_app)
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (QAPP QAPP_quote fixTerm)

local notation "K" => (Algebra.denote Term.k : Behavior)

open Classical in
/-- `t n` denotes a unary program of the oracle that returns the Boolean
selector for the truth value at `n`. -/
def ComputesPredicate (t : Nat → Term) (P : Nat → Prop) : Prop := ∀ n,
  sem qlessTable (t n) = Completion.embed (if P n then K else falseSelector)

theorem falseSelector_not_le_k : ¬ falseSelector ≤ K := by
  intro h
  have he := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl (Top.top : Behavior))
  rw [falseSelector_apply, k_apply] at he
  exact (not_le_of_gt bot_lt_top) he

theorem k_not_le_falseSelector : ¬ K ≤ falseSelector := by
  intro h
  have he := app_mono (app_mono h (le_refl (Top.top : Behavior))) (le_refl (⊥ : Behavior))
  rw [k_apply, falseSelector_apply] at he
  exact (not_le_of_gt bot_lt_top) he

theorem computesPredicate_iff_queries {t : Nat → Term} {P : Nat → Prop} (h : ComputesPredicate t P)
    (n : Nat) : ((.k, t n) ∈ qlessTable ↔ P n) ∧
      ((.app .k .identity, t n) ∈ qlessTable ↔ ¬ P n) := by
  classical
  rw [mem_qlessTable, mem_qlessTable, h, Completion.embed_le_iff, Completion.embed_le_iff]
  change (K ≤ (if P n then K else falseSelector) ↔ P n) ∧
    (falseSelector ≤ (if P n then K else falseSelector) ↔ ¬ P n)
  by_cases he : P n <;> simp [he, falseSelector_not_le_k, k_not_le_falseSelector]

/-- An effectively indexed total Boolean program makes both a predicate
and its complement many-one reducible to the table. -/
theorem computesPredicate_reduces_both {t : Nat → Term} {P : Nat → Prop}
    (h : ComputesPredicate t P) (ht : Computable fun n => encodeTerm (t n)) :
    (∃ f : Nat → Nat, Computable f ∧ ∀ n, f n ∈ tableIndex ↔ P n) ∧
      (∃ f : Nat → Nat, Computable f ∧ ∀ n, f n ∈ tableIndex ↔ ¬ P n) := by
  refine ⟨⟨(fun n => Nat.pair (encodeTerm .k) (encodeTerm (t n))),
    Primrec₂.natPair.to_comp.comp (Computable.const _) ht, fun n => ?_⟩,
    ⟨(fun n => Nat.pair (encodeTerm (.app .k .identity)) (encodeTerm (t n))),
      Primrec₂.natPair.to_comp.comp (Computable.const _) ht, fun n => ?_⟩⟩
  · exact (tableIndex_pair_iff .k (t n)).trans (computesPredicate_iff_queries h n).1
  · exact (tableIndex_pair_iff (.app .k .identity) (t n)).trans (computesPredicate_iff_queries h n).2

def selectQuery (edge root : Behavior) : Behavior := lam2 (v0 ⋆ cst (quote leftCode) ⋆
  (cst QAPP ⋆ cst (quote (fixTerm (programFactory edge))) ⋆ (cst quoteNumeral ⋆ (cst root ⋆ v1))))

theorem selectQuery_apply {root : Behavior} {f : Nat → Nat}
    (h : ∀ n, app root (num n) = num (f n)) (edge o : Behavior) (n : Nat) :
    app (app (selectQuery edge root) (num n)) o =
      app (app o (quote leftCode)) (quote (program edge (f n))) := by
  unfold selectQuery
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app (app o (quote leftCode))
    (app (app QAPP (quote (fixTerm (programFactory edge)))) (app quoteNumeral (app root (num n)))) = _
  rw [h, quoteNumeral_num, QAPP_quote]
  rfl

/-- A true query selects `K` and a false query selects the other Boolean
selector. Exactly one query must belong to the final table. -/
def selectBool (edgeTrue rootTrue edgeFalse rootFalse : Behavior) : Behavior := lam2 (
  cst (Algebra.denote .j) ⋆ (cst (selectQuery edgeTrue rootTrue) ⋆ v1 ⋆ v0 ⋆ cst K) ⋆
    (cst (selectQuery edgeFalse rootFalse) ⋆ v1 ⋆ v0 ⋆ cst falseSelector))

theorem selectBool_apply {rootTrue rootFalse : Behavior} {f g : Nat → Nat}
    (hf : ∀ n, app rootTrue (num n) = num (f n)) (hg : ∀ n, app rootFalse (num n) = num (g n))
    (edgeTrue edgeFalse : Behavior) (F : Finset (Term × Term)) (n : Nat) :
    app (app (selectBool edgeTrue rootTrue edgeFalse rootFalse) (num n)) (oracle F) =
      (if query edgeTrue (f n) ∈ F then K else ⊥) ⊔
      (if query edgeFalse (g n) ∈ F then falseSelector else ⊥) := by
  classical
  unfold selectBool
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app (app (Algebra.denote .j) (app (app (app (selectQuery edgeTrue rootTrue) (num n)) (oracle F)) K))
    (app (app (app (selectQuery edgeFalse rootFalse) (num n)) (oracle F)) falseSelector) = _
  rw [j_apply, selectQuery_apply hf, selectQuery_apply hg, oracle_quote, oracle_quote]
  change app (if query edgeTrue (f n) ∈ F then Hstar.Plotkin.idB else ⊥) K ⊔
    app (if query edgeFalse (g n) ∈ F then Hstar.Plotkin.idB else ⊥) falseSelector = _
  split_ifs <;> simp only [id_app, bot_apply]

private theorem realizes_nat {f : Nat → Nat} (hf : Computable f) :
    ∃ r : Behavior, ∀ n, app r (num n) = num (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  exact ⟨compile c, fun n => (compile_spec c n).trans (by rw [hc]; exact natCode_val_some _)⟩

private theorem iSup_verdict_of_mem {p : Term × Term} (v : Behavior) (hp : p ∈ qlessTable) :
    (⨆ F : Sub qlessTable, Completion.embed (if p ∈ F.1 then v else ⊥)) = Completion.embed v := by
  classical
  refine le_antisymm (iSup_le fun F => ?_) ?_
  · rw [Completion.embed_le_iff]
    split_ifs
    · exact le_rfl
    · exact _root_.bot_le
  · let F : Sub qlessTable := ⟨{p}, by
      simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hp⟩
    have hm : p ∈ F.1 := Finset.mem_singleton_self p
    have h := le_iSup (fun G : Sub qlessTable => Completion.embed (if p ∈ G.1 then v else ⊥)) F
    rwa [ite_eq_left hm] at h

/-- Complementary computable accessibility presentations yield one
finite program computing the Boolean value at each Scott numeral. -/
theorem computesPredicate_of_complementary_accessibility {P : Nat → Prop}
    {eTrue eFalse : Nat → Bool} {f g : Nat → Nat}
    (hcTrue : Computable eTrue) (hcFalse : Computable eFalse) (hf : Computable f) (hg : Computable g)
    (hTrue : ∀ n, P n ↔ Acc (fun i j => eTrue (Nat.pair j i) = true) (f n))
    (hFalse : ∀ n, ¬ P n ↔ Acc (fun i j => eFalse (Nat.pair j i) = true) (g n)) :
    ∃ t : Term, ComputesPredicate (fun n => .app t (numTerm n)) P := by
  classical
  obtain ⟨edgeTrue, heTrue⟩ := exists_computesChild hcTrue
  obtain ⟨edgeFalse, heFalse⟩ := exists_computesChild hcFalse
  obtain ⟨rootTrue, hrTrue⟩ := realizes_nat hf
  obtain ⟨rootFalse, hrFalse⟩ := realizes_nat hg
  refine ⟨termOf (selectBool edgeTrue rootTrue edgeFalse rootFalse), fun n => ?_⟩
  have hTableTrue : query edgeTrue (f n) ∈ qlessTable ↔ P n :=
    (query_mem_qlessTable_iff heTrue _).trans (hTrue n).symm
  have hTableFalse : query edgeFalse (g n) ∈ qlessTable ↔ ¬ P n :=
    (query_mem_qlessTable_iff heFalse _).trans (hFalse n).symm
  simp only [sem, OTerm.osem, OTerm.interp]
  change (⨆ F : Sub qlessTable, Completion.embed (app (app (Algebra.denote
    (termOf (selectBool edgeTrue rootTrue edgeFalse rootFalse))) (Algebra.denote (numTerm n)))
    (oracle F.1))) = _
  simp only [denote_termOf, denote_numTerm, selectBool_apply hrTrue hrFalse]
  by_cases hp : P n
  · simp only [hp, ite_true]
    have hbad (F : Sub qlessTable) : query edgeFalse (g n) ∉ F.1 :=
      fun h => (hTableFalse.mp (F.2 h)) hp
    simpa only [hbad, ite_false, sup_bot_eq] using iSup_verdict_of_mem K (hTableTrue.mpr hp)
  · simp only [hp, ite_false]
    have hbad (F : Sub qlessTable) : query edgeTrue (f n) ∉ F.1 :=
      fun h => hp (hTableTrue.mp (F.2 h))
    simpa only [hbad, ite_false, bot_sup_eq] using iSup_verdict_of_mem falseSelector (hTableFalse.mpr hp)

end Hstar.QLess.Trees
