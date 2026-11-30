module

public import Hstar.Church.NumeralCast
public import Hstar.BasicTypes
import Hstar.CallbackObservations
import Hstar.Semi.Repair
import Hstar.StrictPairCompleteness
import Hstar.TypeConstructionExamples
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-!
# Observation coverage and rejection for the hereditary Church cast

The diagonal test erases the distinction between the iterator and base
argument. Failure of the test gives a constant-section admissible witness
that rejects the whole input. Finite Church trees and all behaviors they
cover are fixed by the raw cast, independent of its closure conjecture.
-/

@[expose] public section

namespace Hstar.ChurchNumeral

open Observation (Behavior Context)
open Observation.Behavior

theorem atom_raw_eq_div : Hereditary.raw atom = div := by
  rw [← TypeConstruction.Examples.polynomial_div]
  apply ext
  intro f
  have he (r s : Behavior) :
      app (Hereditary.action atom r s).1 f = app (Polynomial.transport Fin.elim0 r s) f := by
    have h := Polynomial.generator_apply (m := 0) Fin.elim0 r s f Fin.elim0
    exact h.symm
  apply le_antisymm
  · apply (Hereditary.raw_head_le_iff atom f _ []).mpr
    intro r s h
    change app (Hereditary.action atom r s).1 f ≤ _
    rw [he]
    exact (Polynomial.cast Fin.elim0).transport_le h f
  · apply ((Polynomial.cast Fin.elim0).le_iff f _).mpr
    intro r s h
    change app (Polynomial.transport Fin.elim0 r s) f ≤ _
    rw [← he]
    exact Hereditary.transport_le_raw atom h f

theorem endo_raw_eq_semi : Hereditary.raw endo = rawSemi := by
  have he (r s f : Behavior) :
      app (Hereditary.action endo r s).1 f = Algebra.comp r (Algebra.comp f s) := by
    apply ext
    intro x
    change app (app (Hereditary.action (.arrow atom atom) r s).1 f) x = _
    rw [Hereditary.action_retract_apply, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
    rfl
  apply ext
  intro f
  apply le_antisymm
  · apply (Hereditary.raw_head_le_iff endo f _ []).mpr
    intro r s h
    change app (Hereditary.action endo r s).1 f ≤ _
    rw [he]
    exact (rawSemi_le_iff f _).mp le_rfl r s h
  · apply (rawSemi_le_iff f _).mpr
    intro r s h
    rw [← he]
    exact Hereditary.transport_le_raw endo h f

/-- Collapse both Church arguments to one arbitrary atom answer. -/
def Valid (f : Behavior) : Prop :=
  ∀ z, app (app f (app (Algebra.denote .k) z)) z ≤ z

private theorem constant_handler (r s z : Behavior) :
    Algebra.comp s (Algebra.comp (app (Algebra.denote .k) z) r) = app (Algebra.denote .k) (app s z) := by
  apply ext
  intro x
  rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply, k_apply, k_apply]

theorem valid_raw {f : Behavior} (hf : Valid f) : Valid (app raw f) := by
  intro z
  change applyList (app raw f) [app (Algebra.denote .k) z, z] ≤ z
  apply (raw_head_le_iff f z _).mpr
  intro r s h
  change app (app (app (Hereditary.action typeCode r s).1 f) (app (Algebra.denote .k) z)) z ≤ z
  rw [transport_apply, constant_handler]
  exact (app_mono le_rfl (hf (app s z))).trans ((Algebra.admissible_iff r s).mp h z)

theorem raw_eq_top_of_invalid {f : Behavior} (hf : ¬ Valid f) : app raw f = ⊤ := by
  obtain ⟨z, hz⟩ : ∃ z, ¬ app (app f (app (Algebra.denote .k) z)) z ≤ z := by
    simpa only [Valid, not_forall] using hf
  obtain ⟨c, hc, hcz⟩ : ∃ c : Context, c.act (app (app f (app (Algebra.denote .k) z)) z) ≠ ⊥ ∧ c.act z = ⊥ := by
    by_contra! h
    exact hz (le_of_context_ne_bot h)
  obtain ⟨g, hg⟩ := c.represent
  let r := Algebra.comp div g
  let s := app (Algebra.denote .k) z
  have hs (x : Behavior) : app s x = z := k_apply _ _
  have hh (h : Behavior) : Algebra.comp s (Algebra.comp h r) = app (Algebra.denote .k) z := by
    apply ext
    intro x
    rw [Observation.Behavior.comp_apply, hs, k_apply]
  have hadm : Algebra.Admissible r s := by
    apply (Algebra.admissible_iff _ _).mpr
    intro x
    change app r (app s x) ≤ x
    rw [hs, Observation.Behavior.comp_apply, hg, hcz, div_bot]
    exact _root_.bot_le
  have hre : app (Hereditary.action typeCode r s).1 f = ⊤ := by
    apply ext
    intro h
    apply ext
    intro x
    rw [transport_apply, hh, hs, Observation.Behavior.comp_apply, hg, div_eq_top_of_ne_bot hc, top_apply, top_apply]
  exact _root_.le_top.antisymm (hre ▸ Hereditary.transport_le_raw typeCode hadm f)

theorem raw_eq_top_iff (f : Behavior) : app raw f = ⊤ ↔ ¬ Valid f := by
  refine ⟨?_, raw_eq_top_of_invalid⟩
  intro ht hv
  have hb := valid_raw hv ⊥
  rw [ht, top_apply, top_apply] at hb
  exact not_le_of_gt bot_lt_top hb

/-- At the bottom iterator a Church output is bottom, zero's identity
slice, or top. The argument combines two admissible transports directly. -/
theorem raw_botIterator_cases (f : Behavior) :
    app (app raw f) ⊥ = ⊥ ∨
      app (app raw f) ⊥ = Algebra.denote .identity ∨ app (app raw f) ⊥ = ⊤ := by
  by_cases hv : Valid f
  · let g := app (app raw f) ⊥
    have hi : g ≤ (Algebra.denote .identity : Behavior) := by
      apply le_of_app_le
      intro x
      rw [Observation.Behavior.identity_apply]
      exact (app_mono (app_mono le_rfl _root_.bot_le) le_rfl).trans (valid_raw hv x)
    by_cases hg : g = ⊥
    · exact Or.inl hg
    have hex : ∃ r s, Algebra.Admissible r s ∧
        app (app (Hereditary.action typeCode r s).1 f) ⊥ ≠ ⊥ := by
      by_contra! hz
      apply hg
      apply le_antisymm _ _root_.bot_le
      exact (raw_head_le_iff f ⊥ [⊥]).mpr (fun r s hr => (hz r s hr).le)
    obtain ⟨r, s, hrs, hn⟩ := hex
    let v := app (app (Hereditary.action typeCode r s).1 f) ⊥
    have hinstance (r s : Behavior) (h : Algebra.Admissible r s) :
        app (app (Hereditary.action typeCode r s).1 f) ⊥ ≤ g :=
      app_mono (Hereditary.transport_le_raw typeCode h f) le_rfl
    have htransport (r s x : Behavior) :
        app (app (app (Hereditary.action typeCode r s).1 f) ⊥) x =
          app r (app (app f (app (Algebra.denote .k) (app s ⊥))) (app s x)) := by
      rw [transport_apply]
      have hb : Algebra.comp s (Algebra.comp (⊥ : Behavior) r) =
          app (Algebra.denote .k) (app s ⊥) := by
        apply ext
        intro x
        rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply, bot_apply, k_apply]
      rw [hb]
    have hsemi : app rawSemi v ≤ g := by
      apply (rawSemi_le_iff v g).mpr
      intro u t hut
      apply le_of_app_le
      intro x
      have hb := app_mono (hinstance (Algebra.comp u r) (Algebra.comp s t)
        (Algebra.admissible_comp hut hrs)) (le_refl x)
      rw [htransport, Observation.Behavior.comp_apply,
        Observation.Behavior.comp_apply s t (⊥ : Behavior)] at hb
      change app (Algebra.comp u (Algebra.comp v t)) x ≤ _
      rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
      change app u (app (app (app (Hereditary.action typeCode r s).1 f) ⊥) (app t x)) ≤ _
      rw [htransport, ← Observation.Behavior.comp_apply s t x]
      apply le_trans _ hb
      rw [Observation.Behavior.comp_apply]
      have hs : app s ⊥ ≤ app s (app t ⊥) := app_mono le_rfl _root_.bot_le
      have hf := app_mono (le_refl f) (app_mono (le_refl (Algebra.denote .k : Behavior)) hs)
      exact app_mono le_rfl (app_mono le_rfl (app_mono hf le_rfl))
    rw [rawSemi_eq_semiCandidate,
      semiCandidate_eq_identity_of_le hn ((hinstance r s hrs).trans hi)] at hsemi
    exact Or.inr (Or.inl (hi.antisymm hsemi))
  · exact Or.inr (Or.inr (by rw [raw_eq_top_of_invalid hv, top_apply]))

/-- A single tree can represent any finite join of partial Church trees,
since Tree.join preserves the outer lambda binders. -/
def TreeCover (f : Behavior) : Prop :=
  ∀ c : Context, c.act f ≠ ⊥ → ∃ t : Tree,
    t.term.denote Fin.elim0 ≤ f ∧ c.act (t.term.denote Fin.elim0) ≠ ⊥

theorem raw_fixes_of_treeCover {f : Behavior} (hf : TreeCover f) : app raw f = f := by
  apply Hereditary.raw_fixes_of_typedCover (a := typeCode)
  intro c hc
  obtain ⟨t, hl, ho⟩ := hf c hc
  exact ⟨t.term, t.term_typed, hl, ho⟩

theorem treeCover_of_tree (t : Tree) : TreeCover (t.term.denote Fin.elim0) :=
  fun _ h => ⟨t, le_rfl, h⟩

theorem raw_fixes_of_top_or_treeCover {f : Behavior} (h : f = ⊤ ∨ TreeCover f) :
    app raw f = f := by
  rcases h with rfl | h
  · exact _root_.le_top.antisymm (Hereditary.raw_extensive typeCode _)
  · exact raw_fixes_of_treeCover h

/-- The remaining Church-specific data-coverage obligation asks for one
tree below the actual raw output for every successful finite context. -/
def TreeOutputCover : Prop := ∀ f, TreeCover (app raw f)

/-- It suffices to cover the cast of each closed finite Böhm tree. The
approximant is taken through the entire observation of the cast. -/
theorem treeOutputCover_iff_finite :
    TreeOutputCover ↔ ∀ b : Bohm 0, TreeCover (app raw (b.denote Fin.elim0)) := by
  refine ⟨fun h b => h _, ?_⟩
  intro h f c hc
  obtain ⟨g, hg⟩ := c.represent
  obtain ⟨t, ht⟩ := exists_term g
  let d : Context := .appRight (.ofTerm t) (.appRight (.ofTerm (Hereditary.rawTerm typeCode)) .hole)
  have hd (x : Behavior) : d.act x = c.act (app raw x) := by
    change app (ofCode (.ofTerm t)) (app (ofCode (.ofTerm (Hereditary.rawTerm typeCode))) x) = _
    rw [← denote_eq, ← denote_eq, ht, hg]
    rfl
  obtain ⟨b, hb, hobs⟩ := d.bohm_ne_bot (show d.act f ≠ ⊥ by rwa [hd])
  rw [hd] at hobs
  obtain ⟨u, hu, ho⟩ := h b c hobs
  exact ⟨u, hu.trans (app_mono le_rfl hb), ho⟩

private theorem treeCover_top : TreeCover ⊤ := by
  have h : Tree.top.term.denote Fin.elim0 = ⊤ := by
    apply ext
    intro f
    apply ext
    intro x
    rw [Tree.term_apply, top_apply, top_apply]
    exact denote_top
  rw [← h]
  exact treeCover_of_tree _

theorem church_closure_and_data_iff_outputCover :
    ((TypeConstruction.IsClosure raw) ∧
      ∀ f, app raw f = f → f = ⊤ ∨ TreeCover f) ↔ TreeOutputCover := by
  constructor
  · rintro ⟨hc, hd⟩ f
    rcases hd _ (hc.idempotent f) with h | h
    · rw [h]
      exact treeCover_top
    · exact h
  · intro hc
    refine ⟨?_, fun f hf => Or.inr (hf ▸ hc f)⟩
    exact TypeConstruction.isClosure_of_extensive_idempotent (Hereditary.raw_extensive _)
      (fun f => raw_fixes_of_treeCover (hc f))

end Hstar.ChurchNumeral
