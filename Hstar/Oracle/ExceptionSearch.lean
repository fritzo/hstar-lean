module

import Hstar.Oracle.SetComparison
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.ConditionalMaximum
import Hstar.Oracle.ConditionalCorner

/-! # Countable searches of finite signed comparisons respect joins of like failures -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)

namespace Cover
variable {X : Set Completion} {D E : Completion → Prop}

/-- If the same condition accepts both exceptions it also accepts their join. -/
def Stable (X : Set Completion) (D : Completion → Prop) :=
  ∀ x ∈ X, ∀ y ∈ X, D (exceptionAt X x) → D (exceptionAt X y) →
    D (exceptionAt X x ⊔ exceptionAt X y)

/-- A necessary condition for recognition by countably many finite
Boolean combinations of comparisons. -/
def Search (X : Set Completion) (D : Completion → Prop) :=
  ∃ p : ℕ → Completion → Prop, (∀ n, Stable X (p n)) ∧ ∀ f, D f ↔ ∃ n, p n f

theorem Stable.search (k : Stable X D) : Search X D :=
  ⟨fun _ => D,fun _ => k,fun _ => (exists_const _).symm⟩

theorem positive (X : Set Completion) (a b : Completion) :
    Stable X (fun z => a •ₐ z ≤ b •ₐ z) := by
  obtain ⟨p,q,k⟩ := (Kernel.comparison_iff_tests id (fun f => a •ₐ f ≤ b •ₐ f)).mp
    ⟨a,b,fun _ => Iff.rfl⟩
  intro x j y l u v
  apply (k _).mpr
  intro i t
  have i₁ := (k _).mp u i
    (le_antisymm ((app_mono le_rfl le_sup_left).trans_eq t) (embed_bot_le _))
  have i₂ := (k _).mp v i
    (le_antisymm ((app_mono le_rfl le_sup_right).trans_eq t) (embed_bot_le _))
  exact both j l (q i) i₁ i₂

theorem negative (X : Set Completion) (a b : Completion) :
    Search X (fun z => ¬ a •ₐ z ≤ b •ₐ z) := by
  obtain ⟨p,q,k⟩ := (Kernel.comparison_iff_tests id (fun f => a •ₐ f ≤ b •ₐ f)).mp
    ⟨a,b,fun _ => Iff.rfl⟩
  refine ⟨fun i z => p i •ₐ z = BOT ∧ q i •ₐ z ≠ BOT,?_,fun f => ?_⟩
  · intro i x j y l u v
    refine ⟨both j l _ u.1 v.1,fun h => u.2 ?_⟩
    exact le_antisymm ((app_mono le_rfl le_sup_left).trans_eq h) (embed_bot_le _)
  simp only [k,id,not_forall,exists_prop]

end Cover

end Hstar.Observation.Completion.Relabel
