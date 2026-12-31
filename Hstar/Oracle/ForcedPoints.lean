module

public import Hstar.Oracle.OrbitObservers
public import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Exactly which points are forced by all program comparisons on a domain -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "BOT" => embed (⊥ : Behavior)
open DataTerms (value value_app)

variable {X : Set Completion} {x r : Completion}

def hull (X : Set Completion) : Set Completion :=
  {x | ∀ f g, (∀ y ∈ X, f •ₐ y ≤ g •ₐ y) → f •ₐ x ≤ g •ₐ x}

theorem contains (e : x ∈ X) : x ∈ hull X :=
  fun _ _ k => k _ e

theorem observe_hull (h : TraceTest.Observes X r) : TraceTest.Observes (hull X) r :=
  fun f g => (h f g).trans
    ⟨fun k _ i => i f g k,fun k _ i => k _ (contains i)⟩

theorem equalities :
    x ∈ hull X ↔ ∀ f g, (∀ y ∈ X, f •ₐ y = g •ₐ y) → f •ₐ x = g •ₐ x := by
  refine ⟨fun k f g e => le_antisymm (k f g (fun y i => (e y i).le))
    (k g f (fun y i => (e y i).ge)),?_⟩
  intro k f g e
  have j := k (f ⊔ g) g (fun y i => by rw [sup_app,sup_eq_right.mpr (e y i)])
  rwa [sup_app,sup_eq_right] at j

theorem forced_iff :
    x ∈ hull X ↔ ∀ p, p •ₐ x ≠ BOT → ∃ y ∈ X, y ≤ x ∧ p •ₐ y ≠ BOT := by
  constructor
  · intro h p live
    by_contra! v
    have j := h p (annihilator x) (by
      intro y i
      by_cases a : y ≤ x
      · rw [v y i a]
        exact embed_bot_le _
      rw [annihilator_apply_of_not_le a]
      exact le_embed_top _)
    rw [annihilator_apply_of_le le_rfl] at j
    exact live (le_antisymm j (embed_bot_le _))
  intro k f g e
  by_contra h
  obtain ⟨p,a,b⟩ := (Reflection.separated_iff ..).mpr h
  obtain ⟨y,i,j,v⟩ := k (p ○ f) (by
    rw [comp_apply,a]
    exact fun w => Behavior.bot_ne_top (embedding.injective w.symm))
  rw [comp_apply] at v
  exact v (le_antisymm ((app_mono le_rfl ((e y i).trans
    (app_mono le_rfl j))).trans_eq b) (embed_bot_le _))

theorem limit {d : Completion} (h : ∀ n, iter d n ∈ X) : Y •ₐ d ∈ hull X :=
  fun _ _ k => app_Y_le fun n => (k _ (h n)).trans (app_mono le_rfl (iter_le d n))

end Hstar.Observation.Completion.Relabel
