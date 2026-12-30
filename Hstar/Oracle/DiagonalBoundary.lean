module

public import Hstar.Oracle.DiagonalSelectors
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueRows

/-! # Isolation need not give a diagonal

The projections isolate two pairs with opposite extreme coordinates.
No binary program vanishing on both mixed inputs can even be nonzero
on the first repeated input.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)

private theorem extreme : BOT ≠ TOP :=
  fun h => Behavior.bot_ne_top (embedding.injective h)

/-- A two-input program vanishing at both crossed extremes is bottom. -/
theorem crossed {g : Completion}
    (l : app (app g BOT) TOP = BOT) (r : app (app g TOP) BOT = BOT) : g = BOT := by
  have z := le_antisymm (bot_of_top l.le) (embed_bot_le _)
  by_contra n
  rw [DataPrograms.open_gate z n,top_apply] at r
  exact extreme r.symm

/-- Along any program path from below `y` to `x`, vanishing at both
mixed inputs forces vanishing at the repeated endpoint. -/
theorem path {s f x y : Completion} (u : app f TOP = x) (v : app f BOT ≤ y)
    (l : app (app s y) x = BOT) (r : app (app s x) y = BOT) :
    app (app s x) x = BOT := by
  let g := comp (Orbit.shift f) (comp s f)
  have at_g (a b : Completion) : app (app g a) b = app (app s (app f a)) (app f b) := by
    dsimp only [g]
    rw [comp_apply,Orbit.shift_at,comp_apply]
  have e : g = BOT := by
    apply crossed
    · rw [at_g,u]
      exact le_antisymm ((app_mono (app_mono le_rfl v) le_rfl).trans_eq l) (embed_bot_le _)
    rw [at_g,u]
    exact le_antisymm ((app_mono le_rfl v).trans_eq r) (embed_bot_le _)
  have h := at_g TOP TOP
  rw [u,e,bot_apply,bot_apply] at h
  exact h.symm

def axes (t : Completion) := t = pair TOP BOT ∨ t = pair BOT TOP

private theorem distinct : pair TOP BOT ≠ pair BOT TOP :=
  fun e => extreme (Cut.OpenModel.pair_eq.mp e).2

theorem isolated_axes : Isolated axes := by
  apply isolated_of_singletons
  rintro _ (rfl|rfl)
  · refine ⟨concrete.hd,?_⟩
    rintro _ (rfl|rfl) <;> rw [hd_pair]
    · exact iff_of_false extreme.symm (fun e => e rfl)
    exact iff_of_true rfl distinct.symm
  refine ⟨concrete.tl,?_⟩
  rintro _ (rfl|rfl) <;> rw [tl_pair]
  · exact iff_of_true rfl distinct
  exact iff_of_false extreme.symm (fun e => e rfl)

theorem axes_vanish {s : Completion}
    (h : ∀ x y, axes x → axes y → x ≠ y → app (app s x) y = BOT) :
    app (app s (pair TOP BOT)) (pair TOP BOT) = BOT := by
  let f := concrete.push concrete.i (app K BOT)
  have m (x : Completion) : app f x = pair x BOT := by
    dsimp only [f]
    rw [push_at,k_apply,show concrete.i = embed (Algebra.denote Term.identity) from rfl,
      identity_apply]
  apply path (m TOP) _ (h _ _ (.inr rfl) (.inl rfl) distinct.symm)
    (h _ _ (.inl rfl) (.inr rfl) distinct)
  rw [m]
  exact app_mono le_rfl (embed_bot_le _)

theorem no_detector : ¬ ∃ s, Detects axes s := by
  rintro ⟨s,h⟩
  have m := axes_vanish (s := s) fun _ _ i j e => (h _ _ i j).mpr e
  exact (h _ _ (.inl rfl) (.inl rfl)).mp m rfl

theorem no_certificate : ¬ ∃ s, Certified axes s :=
  fun ⟨s,h⟩ => no_detector ⟨s,h.detects⟩

theorem isolation_insufficient : ∃ D, Isolated D ∧ ¬ ∃ s, Certified D s :=
  ⟨axes,isolated_axes,no_certificate⟩

end Hstar.Observation.Completion.Diagonal
