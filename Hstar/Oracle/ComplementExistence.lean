module

public import Hstar.Oracle.DiscreteComprehension
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Complement existence in the completed model

It suffices to complement the principal lower sets of points in a
carrier. The reverse direction uses arbitrary joins in the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- One witness works on the entire carrier. -/
def Complements (D : Completion → Prop) :=
  ∀ p, ∃ q, ∀ x, D x → (app q x = BOT ↔ app p x ≠ BOT)

def PrincipalComplements (D : Completion → Prop) :=
  ∀ x, D x → ∃ q, ∀ y, D y → (app q y = BOT ↔ ¬ y ≤ x)

variable {D : Completion → Prop}

theorem Complements.principal (h : Complements D) : PrincipalComplements D := by
  intro x _
  obtain ⟨q,hq⟩ := h (annihilator x)
  exact ⟨q,fun y hy => (hq y hy).trans (not_congr annihilator_apply_eq_bot)⟩

theorem PrincipalComplements.antichain (h : PrincipalComplements D)
    {x y : Completion} (hx : D x) (hy : D y) (le : x ≤ y) : x = y := by
  obtain ⟨q,hq⟩ := h x hx
  apply le_antisymm le
  by_contra bad
  have e := (app_mono (le_refl q) le).trans_eq ((hq y hy).mpr bad)
  exact (hq x hx).mp (le_antisymm e (embed_bot_le _)) le_rfl

theorem PrincipalComplements.isolated (h : PrincipalComplements D) : Isolated D := by
  apply isolated_of_singletons
  intro x hx
  obtain ⟨q,hq⟩ := h x hx
  refine ⟨q, fun y hy => (hq y hy).trans (not_congr ?_)⟩
  exact ⟨h.antichain hy hx, Eq.le⟩

theorem principalComplements_iff : PrincipalComplements D ↔ HasKernels D :=
  ⟨fun h => hasKernels_iff.mpr h.isolated, fun h x _ => h (fun y => ¬ y ≤ x)⟩

theorem complements_iff : Complements D ↔ HasKernels D :=
  ⟨fun h => principalComplements_iff.mp h.principal, fun h p => h (fun x => app p x ≠ BOT)⟩

/-- On even one point no single program can compute the complements. -/
theorem no_uniform_complement {x : Completion} (hx : D x) :
    ¬ ∃ c, ∀ p y, D y → (app (app c p) y = BOT ↔ app p y ≠ BOT) := by
  rintro ⟨c,h⟩
  have live : app TOP x ≠ BOT := by
    rw [top_apply]
    exact fun e => Behavior.bot_ne_top (embedding.injective e.symm)
  have le := app_mono (app_mono (le_refl c) (embed_bot_le TOP)) (le_refl x)
  have z := le_antisymm (le.trans_eq ((h TOP x hx).mpr live)) (embed_bot_le _)
  exact (h BOT x hx).mp z (bot_apply _)

end Hstar.Observation.Completion
