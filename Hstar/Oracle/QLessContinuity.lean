module

import Hstar.Oracle.QLessTrees
public import Hstar.Oracle.Saturation
import Hstar.Oracle.SemisetLearning

/-! # Finite iterations do not exhaust the comparison oracle -/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation

/-- Start with no answers and apply the defining rule finitely often. -/
def round : Nat → Table
  | 0 => ∅
  | n + 1 => step (round n)

theorem round_mono : Monotone round := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => exact step.monotone ih

theorem round_sound (n : Nat) : round n ⊆ qlessTable := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [round, show qlessTable = step qlessTable from (OrderHom.map_lfp step).symm]
    exact step.monotone ih

/-- Zero requests every positive row. Positive rows request all smaller
positive rows. Thus row k > 0 first becomes available at round k. -/
private def child (i n : Nat) := 0 < i ∧ (n = 0 ∨ i < n)

private theorem child_realizer : ∃ c : Behavior, Trees.ComputesChild c child := by
  have hp : PrimrecPred (fun p : Nat => child p.unpair.2 p.unpair.1) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)).and
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)).or
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair)))
  classical
  obtain ⟨c, hc⟩ := Trees.exists_computesChild hp.decide.to_comp
  exact ⟨c, by simpa using hc⟩

private theorem row_round {c : Behavior} (h : Trees.ComputesChild c child) (n k : Nat)
    (hk : 0 < k) : Trees.query c k ∈ round n ↔ k ≤ n := by
  induction n generalizing k with
  | zero => simp [round, hk.ne']
  | succ n ih =>
    rw [round, Trees.query_mem_step_iff h]
    constructor
    · intro ha
      by_contra hn
      have := (ih (n + 1) (by omega)).mp (ha (n + 1) ⟨by omega, Or.inr (by omega)⟩)
      omega
    · rintro hn i ⟨hi, hlt⟩
      exact (ih i hi).mpr (by omega)

/-- A single true comparison needs more than every finite iteration. -/
theorem root_after_union :
    ∃ p ∈ step (⋃ n, round n), p ∉ ⋃ n, round n := by
  obtain ⟨c, h⟩ := child_realizer
  refine ⟨Trees.query c 0, (Trees.query_mem_step_iff h _ _).mpr ?_, ?_⟩
  · intro i hi
    exact Set.mem_iUnion.mpr ⟨i, (row_round h i i hi.1).mpr le_rfl⟩
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    have hs : Trees.query c 0 ∈ step (round n) := round_mono (Nat.le_succ n) hn
    have hm := (Trees.query_mem_step_iff h _ _).mp hs (n + 1) ⟨by omega, Or.inl rfl⟩
    exact Nat.not_succ_le_self n ((row_round h n _ (by omega)).mp hm)

theorem step_iUnion_ne : step (⋃ n, round n) ≠ ⋃ n, step (round n) := by
  obtain ⟨p, hp, hn⟩ := root_after_union
  intro e
  obtain ⟨n, h⟩ := Set.mem_iUnion.mp (e ▸ hp : p ∈ ⋃ n, step (round n))
  exact hn (Set.mem_iUnion.mpr ⟨n + 1, h⟩)

theorem round_strict : (⋃ n, round n) ⊂ qlessTable := by
  have hs := Set.iUnion_subset round_sound
  obtain ⟨p, hp, hn⟩ := root_after_union
  have h : p ∈ step qlessTable := step.monotone hs hp
  rw [show step qlessTable = qlessTable from OrderHom.map_lfp step] at h
  exact ⟨hs, fun he => hn (he h)⟩

/-- Even restricting to sound answers, a justified query can require
infinitely many entries of the supplied table. -/
theorem no_finite_support :
    ∃ R : Table, R ⊆ qlessTable ∧ ∃ p ∈ step R, ∀ F : Sub R, p ∉ step F.val := by
  obtain ⟨p, hp, hn⟩ := root_after_union
  refine ⟨_, Set.iUnion_subset round_sound, p, hp, fun F hf => ?_⟩
  obtain ⟨n, h⟩ := finite_stage round_mono F.val fun _ hu => Set.mem_iUnion.mp (F.property hu)
  exact hn (Set.mem_iUnion.mpr ⟨n + 1, step.monotone (show (F.val : Table) ⊆ round n
    from fun {q} hq => h q hq) hf⟩)

/-- In contrast, a single semantic round from *any* table suffices
for pure order. Computing that round is already infinitary. -/
theorem step_const (R : Table) (a b : Term) :
    (a, Term.app .k b) ∈ step R ↔ (Algebra.denote a : Behavior) ≤ Algebra.denote b := by
  change Completion.embed (Algebra.denote a) ≤ sem R (.app .k b) ↔ _
  rw [sem_const, Completion.embed_le_iff]

theorem expand_step (R : Table) (t : Term) :
    meaning (step R) (.app Semiset.expand (.const (PlotkinFlat.quote t))) =
      Semiset.name (Algebra.denote t) := by
  rw [Semiset.expand_spec, Semiset.name]
  congr 1
  ext u
  change u = t ∨ _ ∧ _ ↔ (Algebra.denote u : Behavior) = Algebra.denote t
  rw [step_const, step_const]
  exact ⟨fun h => h.elim (by rintro rfl; rfl) (fun e => le_antisymm e.2 e.1),
    fun e => Or.inr ⟨e.ge, e.le⟩⟩

end Hstar.QLess
