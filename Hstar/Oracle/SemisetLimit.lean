module

public import Hstar.Oracle.Semiset
public import Hstar.ConvergenceUndecidable
import Hstar.Archive.PlotkinRE

/-! # Limits of representing an entire contextual equivalence class by pure syntax -/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior ClosedLambda PlotkinFlat Quoting
open Completion (embed)

local notation "TOP" => (Top.top : Behavior)

open Classical in
private theorem probe {s : Set Term} {b : Behavior} (hb : pack s = embed b) (t : Term) :
    app b (app eqC (quote t)) = if t ∈ s then Plotkin.idB else ⊥ := by
  have he := contains s t
  rw [hb, Completion.app_embed] at he
  exact Completion.embedding.injective he

/-- Exactly the recursively enumerable families admit a pure packed representation. -/
theorem pack_pure_iff (s : Set Term) :
    (∃ b : Behavior, pack s = embed b) ↔
      REPred (fun n => ∃ t, PartrecCompiler.encodeTerm t = n ∧ t ∈ s) := by
  classical
  rw [← semidecidable_iff_re]
  constructor
  · rintro ⟨b, hb⟩
    let w := lam1 (cst b ⋆ (cst eqC ⋆ v0))
    have hw (x : Behavior) : app w x = app b (app eqC x) := by unfold w; beta
    refine ⟨w, fun t => ?_⟩
    rw [hw, probe hb]
    exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · rintro ⟨w, hw⟩
    let emit := lam1 (cst w ⋆ v0 ⋆ (cst (Algebra.denote .box) ⋆ v0))
    have he (x : Behavior) : app emit x = app (app w x) (box x) := by unfold emit box; beta
    refine ⟨app each emit, ?_⟩
    rw [embed_each]
    simp only [he]
    apply le_antisymm
    · refine iSup_le fun t => iSup_le fun ht => le_iSup_of_le t ?_
      rw [(hw t).1 ht, Plotkin.id_app]
    · refine iSup_le fun t => ?_
      by_cases ht : t ∈ s
      · rw [(hw t).1 ht, Plotkin.id_app]
        exact member_le ht
      · rw [(hw t).2 ht, bot_apply]
        exact Completion.embed_bot_le _

/-- If a pure program enumerates precisely the spellings of a property
of behaviors, that property must be upward closed. -/
theorem upward_of_pure {p : Behavior → Prop} {b : Behavior}
    (hb : pack {t | p (Algebra.denote t)} = embed b)
    {x y : Behavior} (hxy : x ≤ y) (hx : p x) : p y := by
  classical
  let g := lam1 (cst (Algebra.denote .j) ⋆ cst x ⋆ (cst b ⋆ (cst eqC ⋆ v0) ⋆ cst y))
  have hg (q : Behavior) : app g q = x ⊔ app (app b (app eqC q)) y := by
    unfold g
    simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    rfl
  have hd := denote_fixTerm g
  rw [hg, probe hb] at hd
  simp only [Set.mem_ofPred_eq] at hd
  split_ifs at hd with h
  · rw [Plotkin.id_app, sup_eq_right.mpr hxy] at hd
    exact hd ▸ h
  · rw [bot_apply, sup_bot_eq] at hd
    exact (h (hd.symm ▸ hx)).elim

/-- A unary prover handle need not be the denotation of a pure tree. -/
theorem name_ne_embed {x : Behavior} (hx : x ≠ TOP) (b : Behavior) : name x ≠ embed b :=
  fun h => hx (upward_of_pure (p := fun z => z = x) h (le_top : x ≤ TOP) rfl).symm

theorem class_not_re {x : Behavior} (hx : x ≠ TOP) :
    ¬ REPred (fun n => ∃ t : Term, PartrecCompiler.encodeTerm t = n ∧ Algebra.denote t = x) := by
  intro h
  obtain ⟨b, hb⟩ := (pack_pure_iff {t | Algebra.denote t = x}).mpr h
  exact name_ne_embed hx b hb

theorem not_monotone_name : ¬ Monotone name :=
  fun h => Behavior.bot_ne_top ((name_le_iff _ _).mp (h (bot_le : (⊥ : Behavior) ≤ TOP)))

end Hstar.Semiset
