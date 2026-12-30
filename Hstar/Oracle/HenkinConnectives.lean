module

public import Hstar.Oracle.HenkinChain
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! # The limiting theory obeys the classical truth tables
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
open Filter
namespace Chain
variable (c : Chain) {n : Nat} (p q : Formula n) (σ : Fin n → Nat)

theorem has_and : c.Has (p.and q) σ ↔ c.Has p σ ∧ c.Has q σ := by
  constructor
  · intro h
    exact ⟨h.mono fun _ i => ⟨.andL (Classical.choice i)⟩,
      h.mono fun _ i => ⟨.andR (Classical.choice i)⟩⟩
  rintro ⟨h,k⟩
  exact (h.and k).mono fun _ i => ⟨.andI (Classical.choice i.1) (Classical.choice i.2)⟩

theorem has_or : c.Has (p.or q) σ ↔ c.Has p σ ∨ c.Has q σ := by
  constructor
  · intro h
    by_cases j : c.Has p σ
    · exact Or.inl j
    refine Or.inr ((h.and ((c.neg p σ).mpr j)).mono fun t i => ?_)
    obtain ⟨⟨a⟩,⟨b⟩⟩ := i
    exact ⟨.orE a (.negE .hyp (.weak b)) .hyp⟩
  rintro (h|h)
  · exact h.mono fun _ i => ⟨.orL (Classical.choice i)⟩
  exact h.mono fun _ i => ⟨.orR (Classical.choice i)⟩

theorem has_imp : c.Has (p.imp q) σ ↔ (c.Has p σ → c.Has q σ) := by
  constructor
  · exact fun h j => (h.and j).mono fun _ i =>
      ⟨.impE (Classical.choice i.1) (Classical.choice i.2)⟩
  intro h
  by_cases j : c.Has p σ
  · exact (h j).mono fun _ i => ⟨.impI (.weak (Classical.choice i))⟩
  exact ((c.neg p σ).mpr j).mono fun _ i => ⟨.impI (.negE .hyp (.weak (Classical.choice i)))⟩

theorem has_iff : c.Has (p.iff q) σ ↔ (c.Has p σ ↔ c.Has q σ) := by
  refine Iff.trans ?_ iff_iff_implies_and_implies.symm
  rw [← c.has_imp,← c.has_imp]
  constructor
  · intro h
    exact ⟨h.mono fun _ i => ⟨.iffL (Classical.choice i)⟩,
      h.mono fun _ i => ⟨.iffR (Classical.choice i)⟩⟩
  rintro ⟨h,k⟩
  refine (h.and k).mono fun _ i => ?_
  obtain ⟨⟨a⟩,⟨b⟩⟩ := i
  exact ⟨.iffI (.impE (.weak a) .hyp) (.impE (.weak b) .hyp)⟩

end Chain

end Hstar.Membership.Henkin
