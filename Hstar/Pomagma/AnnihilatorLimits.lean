module

public import Hstar.Pomagma.Completed
public import Hstar.Oracle.Induction
import Hstar.Oracle.WellFounded
import Hstar.Oracle.HyperarithmeticalSupport

/-! # No comparison program detects all failures of accessibility

On one pure transition even restricting the input to numeral boxes
leaves the greatest certificate outside the comparison language.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Hstar.Observation Hstar.Observation.Completion Hstar.EffectiveHierarchy
open Hstar.QLess Hstar.PartrecCompiler
open Behavior (box)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- A closed observation can detect only a coanalytic family of inputs. -/
theorem Closed.detects {h : Completion} (hh : Closed h) {p : ℕ → Term}
    (hp : Primrec fun n => encodeTerm (p n)) :
    Coanalytic fun n => [] ∈ (app h (embed (Algebra.denote (p n)))).carrier := by
  obtain ⟨t, rfl⟩ := hh
  let m (n : ℕ) := Term.app (.app .s t.abs) (.app .k (p n))
  have hm : Primrec fun n => encodeTerm (m n) :=
    primrec_appIndex.comp (Primrec.const _) (primrec_appIndex.comp (Primrec.const _) hp)
  apply (observation_coanalytic hm []).congr
  intro n
  have he : sem qlessTable (m n) = Semiset.sem (.app t (.const (Algebra.denote (p n)))) := by
    unfold Semiset.sem
    rw [← sem_abs]
    apply sem_congr
    simp only [m, OTerm.abs, Algebra.denote, ClosedLambda.denote_termOf]
  rw [he, Semiset.sem_app, show Semiset.sem (.const (Algebra.denote (p n))) =
    embed (Algebra.denote (p n)) from OTerm.osem_const _]
  rfl

/-- A single additive transition with no closed exact failure test, even
on a primitive recursive family of boxed numerals. -/
theorem no_closed_accessibility_test :
    ∃ (f : Behavior) (r : ℕ → ℕ), Additive (embed f) ∧ Primrec r ∧
      ∀ h : Completion, Closed h →
        ¬ ∀ n, ([] ∈ (app h (embed (box (num (r n))))).carrier ↔
          ¬ embed (box (num (r n))) ≤ inductiveSup Set.univ (embed f)) := by
  obtain ⟨edge, root, hedge, hroot, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
  refine ⟨bind (Reach.transition e), root, bind_additive _, hroot, ?_⟩
  intro h hh ht
  let p (n : ℕ) := Term.app .box (numTerm (root n))
  have hp : Primrec fun n => encodeTerm (p n) :=
    primrec_appIndex.comp (Primrec.const _) (primrec_encodeNum.comp hroot)
  refine tableIndex_not_hyperarithmetical ⟨tableIndex_coanalytic, (hh.detects hp).congr ?_⟩
  intro n
  change ([] ∈ (app h (embed (box (Algebra.denote (numTerm (root n)))))).carrier ↔ _)
  rw [denote_numTerm, ht]
  change _ ↔ ¬ n ∈ Trees.tableIndex
  rw [ha]
  change (¬ embed (box (num (root n))) ≤ wellFoundedPart (Reach.transition e)) ↔ _
  rw [Reach.wellFoundedPart_transition he, Reach.mem_states]

theorem annihilator_not_closed :
    ∃ f : Behavior, Additive (embed f) ∧
      ¬ Closed (annihilator (inductiveSup Set.univ (embed f))) := by
  obtain ⟨f, r, hf, _, hn⟩ := no_closed_accessibility_test
  refine ⟨f, hf, fun hc => hn _ hc fun n => ?_⟩
  by_cases h : embed (box (num (r n))) ≤ inductiveSup Set.univ (embed f)
  · rw [annihilator_apply_of_le h, mem_embed, Behavior.traces_bot]
    simp [h]
  rw [annihilator_apply_of_not_le h, mem_embed]
  exact iff_of_true Behavior.nil_mem_traces_top h

end Hstar.Pomagma.Completed
