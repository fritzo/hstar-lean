module

public import Hstar.Oracle.Selection
public import Hstar.Oracle.Strength
import Hstar.Oracle.CompletedTypes
import Hstar.Oracle.Observability

/-! # One hyperarithmetical subtable for a family of observations -/

@[expose] public noncomputable section

namespace Hstar.QLess

open EffectiveHierarchy PartrecCompiler

private abbrev Rows := List (Nat × Nat)

private def usesRow (ps : Rows) (k : Nat) : Prop := k.unpair ∈ ps

private theorem usesRow_primrec : PrimrecRel usesRow := by
  have hm : PrimrecRel (fun (xs : Rows) b => b ∈ xs) :=
    (Primrec.eq : PrimrecRel (@Eq (Nat × Nat))).exists_mem_list.of_eq fun _ _ => by simp
  exact hm.comp Primrec.fst (Primrec.unpair.comp Primrec.snd)

private theorem union_hyper {α : Type} [Primcodable α] [Inhabited α] {f : α → Rows}
    (hf : Positive fun p : α × Rows => f p.1 = p.2) :
    Hyperarithmetical fun k => ∃ a, usesRow (f a) k := by
  have hp : Positive fun p : (Nat × α) × Rows => f p.1.2 = p.2 :=
    hf.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hm : Arithmetical fun _ (p : (Nat × α) × Rows) => usesRow p.2 p.1.1 :=
    Arithmetical.ofPrimrecPred (usesRow_primrec.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact ⟨(hp.conj (Positive.arith hm)).ex.ex.coanalytic.congr fun k => by simp,
    (hp.conj (Positive.arith hm.neg)).ex.all.coanalytic.congr fun k => by simp⟩

/-- A family of required observations, with coanalytic permission to
skip an obligation. The same sound subtable serves the whole family. -/
theorem observation_support {α : Type} [Primcodable α] [Inhabited α]
    {m : α → Nat} {args : α → List Nat} (hm : Primrec m) (ha : Primrec args)
    {skip : α → Prop} (hs : Positive skip)
    (ht : ∀ a, skip a ∨ observationMatrix Trees.tableIndex (m a) (args a)) :
    ∃ S : Set Nat, S ⊆ Trees.tableIndex ∧ Hyperarithmetical (· ∈ S) ∧
      ∀ a, skip a ∨ observationMatrix S (m a) (args a) := by
  have rows : Positive fun p : α × Rows =>
      ∀ q ∈ p.2, Nat.pair q.1 q.2 ∈ Trees.tableIndex := by
    refine ⟨fun R p => ∀ q ∈ p.2, Nat.pair q.1 q.2 ∈ R, ?_,
      fun h _ hh q hq => h (hh q hq), fun _ => Iff.rfl⟩
    exact (Arithmetical.query (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).forallMem Primrec.snd
  have ok : Positive fun p : α × Rows =>
      ∃ e, Found (applyListIndex (appIndex (m p.1) (oracleIndex p.2)) (args p.1)) e :=
    Positive.arith (convergence_arith (primrec_applyListIndex.comp
      (primrec_appIndex.comp (hm.comp Primrec.fst) (primrec_oracleIndex.comp Primrec.snd))
      (ha.comp Primrec.fst)))
  have cand := rows.conj ((hs.comp Primrec.fst).disj ok)
  obtain ⟨f, hf, hg⟩ := cand.selectEncoded (fun a => by
    rcases ht a with h | ⟨ps, hp, he⟩
    · exact ⟨[], by simp, .inl h⟩
    · exact ⟨ps, hp, .inr he⟩)
  refine ⟨{k | ∃ a, usesRow (f a) k}, ?_, union_hyper hg, fun a => ?_⟩
  · rintro k ⟨a, h⟩
    simpa only [Nat.pair_unpair] using (hf a).1 k.unpair h
  · exact (hf a).2.imp_right fun h => ⟨f a, fun q hq =>
      ⟨a, by simpa only [usesRow, Nat.unpair_pair] using hq⟩, h⟩

open Observation Observation.Behavior ClosedLambda

/-- Support any uniformly indexed family of true comparisons on a
hyperarithmetical domain. Only the complement of the domain is used. -/
theorem comparison_support {α : Type} [Primcodable α] [Inhabited α]
    {a m : α → Term} (ha : Primrec fun i => encodeTerm (a i))
    (hm : Primrec fun i => encodeTerm (m i)) {skip : α → Prop} (hs : Positive skip)
    (ht : ∀ i, skip i ∨ Completion.embed (Algebra.denote (a i)) ≤ sem qlessTable (m i)) :
    ∃ S : Set Nat, S ⊆ Trees.tableIndex ∧ Hyperarithmetical (· ∈ S) ∧
      ∀ i, skip i ∨ Completion.embed (Algebra.denote (a i)) ≤
        sem {p | pairIndex p ∈ S} (m i) := by
  have eqR : {p | pairIndex p ∈ Trees.tableIndex} = qlessTable := by
    ext p
    exact Trees.tableIndex_pair_iff p.1 p.2
  have eq (S : Set Nat) (i : α) :
      (∀ args, (∃ e, Found (applyListIndex (encodeTerm (a i)) args) e) →
        observationMatrix S (encodeTerm (m i)) args) ↔
          Completion.embed (Algebra.denote (a i)) ≤ sem {p | pairIndex p ∈ S} (m i) := by
    have h := (arithmeticStep_iff S (a i) (m i)).trans (mem_step_iff_follows _ _).symm
    simp only [arithmeticStep, pairIndex, Nat.unpair_pair] at h
    exact h
  have fail : Positive fun p : α × List Nat =>
      ¬ ∃ e, Found (applyListIndex (encodeTerm (a p.1)) p.2) e :=
    Positive.arith (convergence_arith
      (primrec_applyListIndex.comp (ha.comp Primrec.fst) Primrec.snd)).neg
  obtain ⟨S, hS, hh, h⟩ := observation_support (hm.comp Primrec.fst) Primrec.snd
    ((hs.comp Primrec.fst).disj fail) (fun p => by
      rcases ht p.1 with h | h
      · exact .inl (.inl h)
      · rw [← eqR, ← eq] at h
        exact or_iff_not_imp_left.mpr fun hn => h _ (by_contra fun hf => hn (.inr hf)))
  refine ⟨S, hS, hh, fun i => or_iff_not_imp_left.mpr fun hn => (eq S i).mp fun args ha => ?_⟩
  exact (h (i, args)).resolve_left fun he => (he.resolve_left hn) ha

/-- One hyperarithmetical subtable preserves the original uncast
program on every input, including every observation of its result. -/
theorem ComputesPredicate.support {t : Term} {P : Nat → Prop} (h : ComputesPredicate t P) :
    ∃ S : Set Nat, S ⊆ Trees.tableIndex ∧ Hyperarithmetical (· ∈ S) ∧
      ∀ n, sem {p | pairIndex p ∈ S} (.app t (numTerm n)) =
        sem qlessTable (.app t (numTerm n)) := by
  classical
  let a (p : Nat × Bool) := if p.2 then Term.k else termOf falseSelector
  let m (p : Nat × Bool) := Term.app t (numTerm p.1)
  let skip (p : Nat × Bool) := (p.2 = true ∧ ¬ P p.1) ∨ (¬ p.2 = true ∧ P p.1)
  have hb : Arithmetical fun _ (p : Nat × Bool) => p.2 = true :=
    Arithmetical.ofPrimrecPred (Primrec.eq.comp Primrec.snd (Primrec.const true))
  have hp := h.hyperarithmetical
  have hs : Positive skip := ((Positive.arith hb).conj
    ((Positive.ofCoanalytic hp.2).comp Primrec.fst)).disj
      ((Positive.arith hb.neg).conj ((Positive.ofCoanalytic hp.1).comp Primrec.fst))
  have ha : Primrec fun p => encodeTerm (a p) := by
    simp only [a, apply_ite encodeTerm]
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const _) (Primrec.const _)
  have hm : Primrec fun p => encodeTerm (m p) :=
    primrec_appIndex.comp (Primrec.const (encodeTerm t)) (primrec_encodeNum.comp Primrec.fst)
  obtain ⟨S, hS, hh, hc⟩ := comparison_support ha hm hs (fun ⟨n, b⟩ => by
    cases b <;> by_cases hn : P n <;> simp [skip, a, m, h n, hn, denote_termOf])
  refine ⟨S, hS, hh, fun n => le_antisymm (meaning_mono ?_ _) ?_⟩
  · exact fun p hp => (Trees.tableIndex_pair_iff p.1 p.2).mp (hS hp)
  · rw [h n]
    by_cases hn : P n
    · simpa [a, m, hn] using (hc (n, true)).resolve_left (by simp [skip, hn])
    · simpa [a, m, hn, denote_termOf] using (hc (n, false)).resolve_left (by simp [skip, hn])

open PlotkinFlat

theorem tableIndex_not_hyperarithmetical : ¬ Hyperarithmetical (· ∈ Trees.tableIndex) := by
  intro h
  have hd : Coanalytic fun n => trueTrace n n := by
    apply observation_coanalytic (m := fun n => .app (decodeSyntax n) (numTerm n))
    exact primrec_appIndex.comp (Primrec.id.of_eq fun n => (encode_decodeSyntax n).symm)
      primrec_encodeNum
  obtain ⟨f, hf, he⟩ := coanalytic_reduces_to_tableIndex hd
  exact trueTrace_diagonal_not_hyperarithmetical
    ⟨hd, ((Positive.ofCoanalytic h.2).comp hf).coanalytic.congr fun n => not_congr (he n)⟩

local notation "K" => (Algebra.denote Term.k : Behavior)

private def probe (a b : Term) : Term :=
  .app .k (OTerm.app (ask (quote a) (quote b)) (.const K)).abs

open Classical in
private theorem probe_spec (R : Table) (a b : Term) (n : Nat) :
    sem R (.app (probe a b) (numTerm n)) =
      Completion.embed (if (a, b) ∈ R then K else (⊥ : Behavior)) := by
  classical
  rw [sem_congr R (m := .app (probe a b) (numTerm n))
    (m' := (OTerm.app (ask (quote a) (quote b)) (.const K)).abs)
    (k_apply _ (Algebra.denote (numTerm n))), sem_abs]
  have eq := OTerm.osem_app_of_embed (directed_approx R)
    (meaning_ask_quote R a b) (OTerm.osem_const K)
  split_ifs at eq ⊢ <;> simp_all only [Plotkin.id_app, bot_apply]

/-- Even preserving every implementation of the constant true predicate
forces every true comparison row. -/
theorem contains_of_preserves_true {R : Table}
    (h : ∀ t, ComputesPredicate t (fun _ => True) →
      sem R (.app t (numTerm 0)) = sem qlessTable (.app t (numTerm 0))) :
    qlessTable ⊆ R := by
  classical
  rintro ⟨a, b⟩ hab
  have he := h (probe a b) (fun n => by simp [probe_spec, hab])
  by_contra hn
  have hk : Completion.embed K ≤ Completion.embed ⊥ := by
    simpa only [probe_spec, ite_true, ite_false, hab, hn] using he.ge
  have hb := le_bot_iff.mp ((Completion.embed_le_iff _ _).mp hk)
  have hx := congrArg (fun k => app (app k Plotkin.idB) Plotkin.idB) hb
  exact Plotkin.idB_ne_bot (by simpa only [k_apply, bot_apply] using hx)

theorem no_uniform_support :
    ¬ ∃ S : Set Nat, S ⊆ Trees.tableIndex ∧ Hyperarithmetical (· ∈ S) ∧
      ∀ t, ComputesPredicate t (fun _ => True) →
        sem {p | pairIndex p ∈ S} (.app t (numTerm 0)) = sem qlessTable (.app t (numTerm 0)) := by
  rintro ⟨S, hs, hh, hp⟩
  have he : Trees.tableIndex = S := Set.Subset.antisymm (by
    intro k hk
    obtain ⟨p, rfl⟩ := pairIndex_surjective k
    exact contains_of_preserves_true hp ((Trees.tableIndex_pair_iff p.1 p.2).mp hk)) hs
  exact tableIndex_not_hyperarithmetical (he.symm ▸ hh)

end Hstar.QLess
