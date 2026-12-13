module

import Hstar.Oracle.Observability
import Hstar.Oracle.HyperarithmeticalSupport
public import Hstar.Oracle.Boundedness
import Hstar.Oracle.TreeLaws

/-! # Learning comparison rows along a supplied well-order -/

@[expose] public noncomputable section

namespace Hstar.QLess

open EffectiveHierarchy PartrecCompiler Arithmetical Ordinal

theorem rows_iff (o : Ordinal.{0}) (k : Nat) :
    k ∈ rows o ↔ ∃ i < o, arithmeticStep (rows i) k := by
  refine ⟨?_, fun ⟨_, hi, h⟩ => rows_step hi h⟩
  obtain ⟨⟨a, m⟩, rfl⟩ := pairIndex_surjective k
  rw [rows_pair, mem_stage_iff]
  rintro ⟨i, hi, hm⟩
  refine ⟨i, hi, ?_⟩
  rw [arithmeticStep_iff, show {p | pairIndex p ∈ rows i} = stage i from Set.ext (rows_pair i),
    ← mem_step_iff_follows]
  exact hm

namespace History

open Encodable (encode)

variable {α : Type} [Primcodable α] (r : α → α → Prop)

def read (H : Set Nat) (i : α) (k : Nat) := Nat.pair (encode i) k ∈ H

def past (H : Set Nat) (i : α) : Set Nat := {k | ∃ j, r j i ∧ read H j k}

def Valid (H : Set Nat) := ∀ i k, read H i k ↔ arithmeticStep (past r H i) k

def output (H : Set Nat) (k : Nat) := ∃ i : α, read H i k

variable [IsWellOrder α r]

def canonical : Set Nat :=
  {n | ∃ i, n.unpair.1 = encode i ∧ arithmeticStep (rows (typein r i)) n.unpair.2}

theorem read_canonical (i : α) (k : Nat) :
    read (canonical r) i k ↔ arithmeticStep (rows (typein r i)) k := by
  simp [read, canonical, Encodable.encode_injective.eq_iff]

theorem past_eq {H : Set Nat} {i : α}
    (h : ∀ j, r j i → ∀ k, read H j k ↔ arithmeticStep (rows (typein r j)) k) :
    past r H i = rows (typein r i) := by
  ext k
  rw [rows_iff]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨_, (typein_lt_typein r).mpr hj, (h j hj k).mp hk⟩
  · rintro ⟨o, ho, hk⟩
    obtain ⟨j, rfl⟩ := typein_surj r (ho.trans (typein_lt_type r i))
    have hj := (typein_lt_typein r).mp ho
    exact ⟨j, hj, (h j hj k).mpr hk⟩

theorem valid_canonical : Valid r (canonical r) := by
  intro i k
  rw [past_eq r (i := i) (H := canonical r) (fun j _ => read_canonical r j), read_canonical]

theorem agreement {H : Set Nat} (h : Valid r H) (i : α) :
    ∀ k, read H i k ↔ arithmeticStep (rows (typein r i)) k := by
  induction i using (IsWellOrder.wf (r := r)).induction with
  | h i ih => exact fun k => by rw [h, past_eq r ih]

theorem output_iff {H : Set Nat} (h : Valid r H) (k : Nat) :
    output (α := α) H k ↔ k ∈ rows (type r) := by
  rw [rows_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, typein_lt_type r i, (agreement r h i k).mp hi⟩
  · rintro ⟨o, ho, hk⟩
    obtain ⟨i, rfl⟩ := typein_surj r ho
    exact ⟨i, (agreement r h i k).mpr hk⟩

omit [IsWellOrder α r] in
theorem read_arith : Arithmetical fun x (p : α × Nat) => read (asSet x) p.1 p.2 :=
  query (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)

variable [Inhabited α]

omit [IsWellOrder α r] in
theorem past_arith (hr : PrimrecRel r) :
    Arithmetical fun x (p : α × Nat) => p.2 ∈ past r (asSet x) p.1 :=
  ((ofPrimrecPred (hr.comp Primrec.snd (Primrec.fst.comp Primrec.fst))).conj
    (read_arith.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))).ex

private abbrev Inputs (α : Type) := (α × Nat) × List Nat
private abbrev Ps := List (Nat × Nat)

omit [IsWellOrder α r] in
theorem step_arith (hr : PrimrecRel r) :
    Arithmetical fun x (p : α × Nat) => arithmeticStep (past r (asSet x) p.1) p.2 := by
  have a : Primrec fun p : Inputs α => p.1.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have m : Primrec fun p : Inputs α => p.1.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have ps : Arithmetical fun x (p : Inputs α × Ps) =>
      ∀ b ∈ p.2, Nat.pair b.1 b.2 ∈ past r (asSet x) p.1.1.1 := by
    refine Arithmetical.forallMem (p := fun x (p : (Inputs α × Ps) × (Nat × Nat)) =>
      Nat.pair p.2.1 p.2.2 ∈ past r (asSet x) p.1.1.1.1) ?_ Primrec.snd
    exact (past_arith r hr).comp
      ((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  exact ((convergence_arith (primrec_applyListIndex.comp a Primrec.snd)).imp
    (ps.conj (convergence_arith (primrec_applyListIndex.comp
      (primrec_appIndex.comp (m.comp Primrec.fst) (primrec_oracleIndex.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)))).ex).all

omit [IsWellOrder α r] in
theorem valid_arith (hr : PrimrecRel r) :
    Arithmetical fun x (_ : Nat) => Valid r (asSet x) :=
  ((read_arith.iff (step_arith r hr)).all.comp Primrec.snd).all

end History

open History

theorem rows_hyper {o : Ordinal.{0}} (ho : Presented o) :
    Hyperarithmetical (· ∈ rows o) := by
  obtain ⟨α, inst, r, hr, hw, rfl⟩ := ho
  apply ImplicitlyObservable.hyperarithmetical
  rcases isEmpty_or_nonempty α with h | h
  · have ht : Arithmetical fun _ (_ : Nat) => True :=
      (ofPrimrecPred (Primrec.eq.comp (Primrec.id (α := Nat)) Primrec.id)).congr
        fun _ _ => by simp
    refine ⟨fun _ => True, fun _ _ => ¬ True, ht, ht.neg, ⟨∅, trivial⟩, fun _ _ k => ?_⟩
    change ¬ True ↔ k ∈ rows (type r)
    rw [← output_iff r (valid_canonical r)]
    simp [output]
  · let _ := Classical.inhabited_of_nonempty h
    exact ⟨Valid r, output (α := α), valid_arith r hr,
      (read_arith.comp (Primrec.snd.pair Primrec.fst)).ex,
      ⟨_, valid_canonical r⟩, fun _ hv => output_iff r hv⟩

theorem image_table : pairIndex '' qlessTable = Trees.tableIndex := by
  ext k
  obtain ⟨⟨a, b⟩, rfl⟩ := pairIndex_surjective k
  exact pairIndex_injective.mem_set_image.trans (Trees.tableIndex_pair_iff a b).symm

theorem rows_sound (o : Ordinal.{0}) : rows o ⊆ Trees.tableIndex :=
  image_table ▸ (Set.image_mono (stage_sound o) : rows o ⊆ pairIndex '' qlessTable)

theorem covered_iff (k : Nat) : k ∈ Trees.tableIndex ↔ ∃ o, Presented o ∧ k ∈ rows o := by
  refine ⟨fun hk => ?_, fun ⟨o, _, h⟩ => rows_sound o h⟩
  have a : Arithmetical fun _ (n : Nat) => ¬ n = k :=
    (ofPrimrecPred (Primrec.eq.comp Primrec.id (Primrec.const k))).neg
  obtain ⟨o, ho, hs⟩ := bounded_rows (S := {k}) (Set.singleton_subset_iff.mpr hk)
    (a.allSequences.congr fun n => by simp)
  exact ⟨o, ho, hs rfl⟩

/-- Even an arithmetically described stream of sound batches misses a row. -/
theorem misses_row (batch : Nat → Set Nat)
    (ha : Arithmetical fun _ (p : Nat × Nat) => p.1 ∈ batch p.2)
    (hs : ∀ n, batch n ⊆ Trees.tableIndex) :
    ∃ k ∈ Trees.tableIndex, ∀ n, k ∉ batch n := by
  by_contra! hn
  have he (k) : (∃ n, k ∈ batch n) ↔ k ∈ Trees.tableIndex :=
    ⟨fun ⟨n, h⟩ => hs n h, hn k⟩
  exact tableIndex_not_hyperarithmetical
    ⟨ha.ex.allSequences.congr fun k => by simp [he k],
      ha.ex.neg.allSequences.congr fun k => by simp [he k]⟩

theorem stage_ne_table {o : Ordinal.{0}} (ho : Presented o) : stage o ≠ qlessTable := by
  intro h
  have hh := rows_hyper ho
  unfold rows at hh
  rw [h, image_table] at hh
  exact tableIndex_not_hyperarithmetical hh

/-- One primitive recursive request per input. Every true instance
arrives by the deadline and a false one never arrives. -/
def LearnedBy (P : Nat → Prop) (o : Ordinal.{0}) :=
  ∃ f : Nat → Nat, Primrec f ∧ ∀ n,
    (P n → f n ∈ rows o) ∧ (f n ∈ Trees.tableIndex → P n)

variable {P : Nat → Prop} {o : Ordinal.{0}}

theorem LearnedBy.mono (h : LearnedBy P o) {j} (hj : o ≤ j) : LearnedBy P j := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun n => ⟨fun hp => Set.image_mono (stage_mono hj) ((he n).1 hp), (he n).2⟩⟩

theorem LearnedBy.hyper (h : LearnedBy P o) (ho : Presented o) : Hyperarithmetical P := by
  obtain ⟨f, hf, he⟩ := h
  have eq (n) : f n ∈ rows o ↔ P n :=
    ⟨fun hm => (he n).2 (rows_sound o hm), (he n).1⟩
  have hh := rows_hyper ho
  exact ⟨((Positive.ofCoanalytic hh.1).comp hf).coanalytic.congr eq,
    ((Positive.ofCoanalytic hh.2).comp hf).coanalytic.congr fun n => not_congr (eq n)⟩

theorem learnedBy_of_hyper (h : Hyperarithmetical P) : ∃ o, Presented o ∧ LearnedBy P o := by
  obtain ⟨f, hf, he⟩ := coanalytic_reduces_to_tableIndex h.1
  let S := {k | ∃ n, f n = k ∧ P n}
  have hs : S ⊆ Trees.tableIndex := by
    rintro k ⟨n, rfl, hn⟩
    exact (he n).mpr hn
  have ne : Arithmetical fun _ (p : Nat × Nat) => ¬ f p.2 = p.1 :=
    (ofPrimrecPred (Primrec.eq.comp (hf.comp Primrec.snd) Primrec.fst)).neg
  have ha : Coanalytic (· ∉ S) :=
    ((Positive.arith ne).disj ((Positive.ofCoanalytic h.2).comp Primrec.snd)).all.coanalytic.congr
      fun k => by simp [S, or_iff_not_imp_left]
  obtain ⟨o, ho, hb⟩ := bounded_rows hs ha
  exact ⟨_, ho, f, hf, fun n => ⟨fun hn => hb ⟨n, rfl, hn⟩, (he n).mp⟩⟩

/-- Two positive requests, one shared deadline, no inference from silence. -/
theorem learns_iff_hyper :
    (∃ o, Presented o ∧ LearnedBy P o ∧ LearnedBy (fun n => ¬ P n) o) ↔ Hyperarithmetical P := by
  refine ⟨fun ⟨_, ho, h, _⟩ => h.hyper ho, fun h => ?_⟩
  obtain ⟨i, hi, hp⟩ := learnedBy_of_hyper h
  obtain ⟨j, hj, hn⟩ := learnedBy_of_hyper (P := fun n => ¬ P n)
    ⟨h.2, h.1.congr fun n => not_not.symm⟩
  rcases le_total i j with h | h
  · exact ⟨_, hj, hp.mono h, hn⟩
  · exact ⟨_, hi, hp, hn.mono h⟩

end Hstar.QLess
