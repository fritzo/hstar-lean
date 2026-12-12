module

public import Hstar.Oracle.Semiset
public import Hstar.Oracle.QLess

/-! # Growing an extensional semiset from one spelling

The seed is present even with an empty comparison table. Every other
spelling requires just the two comparisons certifying its equality.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open ClosedLambda Observation Observation.Behavior PlotkinFlat Quoting
open Completion (embed)
open QLess (Table qlessTable oracle)

/-- The candidates certified by this table, plus the seed. -/
def neighbors (R : Table) (t : Term) : Set Term :=
  {u | u = t ∨ (t, .app .k u) ∈ R ∧ (u, .app .k t) ∈ R}

theorem neighbors_mono {R S : Table} (h : R ⊆ S) (t : Term) :
    neighbors R t ⊆ neighbors S t :=
  fun _ hu => hu.imp_right fun h' => ⟨h h'.1, h h'.2⟩

theorem neighbors_final (t : Term) :
    neighbors qlessTable t = {u | (Algebra.denote u : Behavior) = Algebra.denote t} := by
  ext u
  change u = t ∨ _ ↔ _
  rw [← QLess.eq_iff_qless]
  exact ⟨fun h => h.elim (fun he => by subst u; rfl) Eq.symm, fun h => Or.inr h.symm⟩

/-- Test equality before boxing the candidate. -/
def candidate : Behavior := lam3 (
  v2 ⋆ v1 ⋆ (cst QAPP ⋆ cst (quote .k) ⋆ v0) ⋆
    (v2 ⋆ v0 ⋆ (cst QAPP ⋆ cst (quote .k) ⋆ v1) ⋆ (cst (Algebra.denote .box) ⋆ v0)))

def grow : Behavior := lam2 (
  cst (Algebra.denote .j) ⋆ (cst (Algebra.denote .box) ⋆ v0) ⋆
    (cst each ⋆ (cst candidate ⋆ v1 ⋆ v0)))

private theorem candidate_apply (F : Finset (Term × Term)) (t u : Term) :
    app (app (app candidate (oracle F)) (quote t)) (quote u) =
      if (t, Term.app .k u) ∈ F ∧ (u, Term.app .k t) ∈ F then box (quote u) else ⊥ := by
  have he (o x y : Behavior) : app (app (app candidate o) x) y =
      app (app (app o x) (app (app QAPP (quote .k)) y))
        (app (app (app o y) (app (app QAPP (quote .k)) x)) (box y)) := by
    unfold candidate box; beta
  rw [he, QAPP_quote, QAPP_quote, QLess.oracle_quote, QLess.oracle_quote]
  split_ifs <;> simp_all only [Plotkin.id_app, bot_apply, and_self, not_true_eq_false, and_false,
    false_and]

theorem grow_stage (F : Finset (Term × Term)) (t : Term) :
    embed (app (app grow (oracle F)) (quote t)) = pack (neighbors F t) := by
  have he (o x : Behavior) : app (app grow o) x =
      box x ⊔ app each (app (app candidate o) x) := by
    unfold grow box
    simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    rfl
  rw [he, Completion.embed_sup, embed_each]
  simp only [candidate_apply]
  apply le_antisymm
  · refine sup_le (member_le (Or.inl rfl)) (iSup_le fun u => ?_)
    split_ifs with h
    · exact member_le (Or.inr h)
    · exact Completion.embed_bot_le _
  · refine iSup_le fun u => iSup_le fun hu => ?_
    rcases hu with rfl | h
    · exact le_sup_left
    · refine le_trans (le_iSup_of_le u ?_) le_sup_right
      change (t, Term.app .k u) ∈ F ∧ (u, Term.app .k t) ∈ F at h
      rw [ite_eq_left h]

/-- A single finite oracle term, independent of the input syntax. -/
def expand : OTerm := QLess.prog grow

theorem expand_spec (R : Table) (t : Term) :
    QLess.meaning R (.app expand (.const (quote t))) = pack (neighbors R t) := by
  change (⨆ F : QLess.Sub R, embed (app (app grow (oracle F.val)) (quote t))) = _
  simp only [grow_stage]
  refine le_antisymm (iSup_le fun F => pack_mono (neighbors_mono F.property t)) ?_
  refine iSup_le fun u => iSup_le fun hu => ?_
  rcases hu with rfl | h
  · exact le_iSup_of_le (⟨∅, by simp⟩ : QLess.Sub R) (member_le (Or.inl rfl))
  · let F : QLess.Sub R := ⟨{(t, .app .k u), (u, .app .k t)}, by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h.1
      · exact h.2⟩
    exact le_iSup_of_le F (member_le (Or.inr (by simp [F])))

theorem expand_name (t : Term) :
    QLess.meaning qlessTable (.app expand (.const (quote t))) = name (Algebra.denote t) := by
  rw [expand_spec, neighbors_final]
  rfl

end Hstar.Semiset
