module

public import Hstar.Oracle.ReachStage
public import Hstar.Oracle.Learning
import Hstar.Oracle.HyperarithmeticalSupport

/-! # One fixed BOOX transition requires every computable ordinal -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Reach

open Hstar.EffectiveHierarchy Hstar.QLess History Ordinal Arithmetical

variable {α : Type} [Primcodable α] (s : α → α → Prop) (r : ℕ → ℕ → Prop)

/-- Each marked node supplies a strictly earlier mark for each child. -/
def certificate (H : Set ℕ) :=
  ∀ i n, History.read H i n → ∀ m, r m n → m ∈ past s H i

private theorem cert_arith [Inhabited α] (hs : PrimrecRel s) (hr : PrimrecRel r) :
    Arithmetical fun x (_ : ℕ) => certificate s r (asSet x) := by
  have h : Arithmetical fun x (p : α × ℕ) =>
      History.read (asSet x) p.1 p.2 → ∀ m, r m p.2 → m ∈ past s (asSet x) p.1 :=
    read_arith.imp (((ofPrimrecPred (hr.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).imp
      ((past_arith s hs).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).all)
  exact (h.all.comp Primrec.snd).all

private theorem sound [IsWellOrder α s] {H : Set ℕ} (h : certificate s r H)
    (i : α) : ∀ n, History.read H i n → Acc r n := by
  induction i using (IsWellOrder.wf (r := s)).induction with
  | h i ih =>
    intro n hn
    apply Acc.intro
    intro m hm
    obtain ⟨j, hj, hh⟩ := h i n hn m hm
    exact ih j hj m hh

private theorem complete [IsWellOrder α s] (n : ℕ) (ha : Acc r n) (hb : ha.rank < type s) :
    ∃ H, certificate s r H ∧ output (α := α) H n := by
  let H := {p : ℕ | ∃ i, p.unpair.1 = Encodable.encode i ∧
    ∃ h : Acc r p.unpair.2, h.rank = typein s i}
  have he (i : α) (k : ℕ) : History.read H i k ↔ ∃ h : Acc r k, h.rank = typein s i := by
    simp [History.read, H, Encodable.encode_injective.eq_iff]
  refine ⟨H, ?_, ?_⟩
  · intro i k hk m hm
    obtain ⟨h, hi⟩ := (he i k).mp hk
    have lt := (h.rank_lt_of_rel hm).trans_eq hi
    obtain ⟨j, hj⟩ := typein_surj s (lt.trans (typein_lt_type s i))
    exact ⟨j, (typein_lt_typein s).mp (hj.trans_lt lt), (he j m).mpr ⟨_, hj.symm⟩⟩
  · obtain ⟨i, hi⟩ := typein_surj s hb
    exact ⟨i, (he i n).mpr ⟨ha, hi.symm⟩⟩

variable {r} {root : ℕ → ℕ}

theorem rank_cutoff (hr : PrimrecRel r) (hf : Primrec root)
    (ha : ∀ n, n ∈ Trees.tableIndex ↔ Acc r (root n)) {o : Ordinal.{0}}
    (hb : ∀ n (h : Acc r (root n)), h.rank < o) : cutoff ≤ o := by
  apply cutoff_spec.2
  intro j hj
  by_contra! lt
  obtain ⟨β, inst, t, ht, hw, rfl⟩ := hj
  obtain ⟨b, _⟩ := typein_surj t lt
  let : Inhabited β := ⟨b⟩
  have out : Arithmetical fun x n => output (α := β) (asSet x) (root n) :=
    (read_arith.comp (Primrec.snd.pair (hf.comp Primrec.fst))).ex
  apply tableIndex_not_hyperarithmetical
  refine ⟨tableIndex_coanalytic, ((cert_arith t r ht hr).imp out.neg).allSequences.congr fun n => ?_⟩
  refine (forall_asSet_iff (p := fun H => certificate t r H →
    ¬ output (α := β) H (root n))).trans ?_
  constructor
  · intro h hn
    have a := (ha n).mp hn
    obtain ⟨H, hc, ho⟩ := complete t r _ a ((hb n a).trans lt)
    exact h H hc ho
  · rintro hn H hc ⟨i, hi⟩
    exact hn ((ha n).mpr (sound t r hc i _ hi))

theorem sharp : ∃ e : Behavior, ∀ o : Ordinal.{0},
    stage e o = wellFoundedPart (transition e) ↔ cutoff ≤ o := by
  obtain ⟨edge, f, he, hf, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  let g (i n : ℕ) := edge (Nat.pair n i) = true
  have hg : PrimrecRel g :=
    Primrec.eq.comp (he.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
  obtain ⟨e, hh⟩ := Trees.exists_computesChild he.to_comp
  refine ⟨e, fun o => ⟨fun h => rank_cutoff hg hf ha ?_, fun h => le_antisymm (stage_sound _ _) ?_⟩⟩
  · intro n hn
    have hm := (mem_states (f n)).mpr hn
    rw [← wellFoundedPart_transition hh, ← h, stage_iff hh] at hm
    exact hm.choose_spec
  · rw [← full hh hg]
    exact OrdinalApprox.lfpApprox_mono_right _ h

end Hstar.Observation.Completion.Reach
