module

public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Data as isolated maximal points of an invariant hull

Intersect all invariant zero sets containing the seed. This admits partial
inputs. For selectable data, requiring an observation with a greatest point
in that intersection recovers exactly the finite iterates.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation

local notation "BOT" => embed (⊥ : Behavior)
local notation "S" => embed (Algebra.denote Term.s)

/-- A point is in the hull when every test vanishing on the carrier also
vanishes at that point. -/
def Hull (D : Completion → Prop) (x : Completion) :=
  ∀ p, (∀ y, D y → app p y = BOT) → app p x = BOT

/-- A relative neighborhood has x as its greatest point. -/
def IsObservedMaximum (A : Completion → Prop) (x : Completion) :=
  A x ∧ ∃ p, app p x ≠ BOT ∧ ∀ y, A y → app p y ≠ BOT → y ≤ x

variable {D : Completion → Prop} {e x : Completion}

theorem hull_of_mem (hx : D x) : Hull D x := fun _ h => h x hx

theorem hull_iff_box (he : Enumerates D e) : Hull D x ↔ app box x ≤ e := by
  constructor
  · intro h
    apply le_of_app_le
    intro f
    rw [box_at, ← annihilator_apply_eq_bot]
    have zero : app (comp (annihilator (app e f)) f) x = BOT := by
      apply h
      intro y hy
      rw [comp_apply, annihilator_apply_eq_bot, he]
      exact le_iSup_of_le ⟨y, hy⟩ le_rfl
    rwa [comp_apply] at zero
  intro le p hp
  have t := app_mono le (le_refl p)
  rw [box_at, he] at t
  exact le_antisymm (t.trans (iSup_le fun y => (hp _ y.property).le)) (embed_bot_le _)

/-- On a selectable domain, no extra maximal point with an isolating
observation can occur in the hull. -/
theorem observed_maximum_hull_iff (hs : Selectable D) : IsObservedMaximum (Hull D) x ↔ D x := by
  have peak (t : Completion) (ht : D t) : IsObservedMaximum (Hull D) t := by
    obtain ⟨q, hq, off⟩ := hs t ht
    refine ⟨hull_of_mem ht, q, fun eq => Plotkin.idB_ne_bot (embedding.injective (hq.symm.trans eq)),
      fun y hy live => ?_⟩
    have zero := hy (app (app S q) (annihilator t)) (by
      intro u hu
      rw [subs_apply]
      by_cases eq : u = t
      · rw [eq, hq, identity_apply, annihilator_apply_of_le le_rfl]
      rw [off u hu eq, bot_apply])
    rw [subs_apply] at zero
    by_contra ne
    rw [annihilator_apply_of_not_le ne] at zero
    exact live (le_antisymm (bot_of_top zero.le) (embed_bot_le _))
  refine ⟨?_, peak x⟩
  rintro ⟨hx, p, live, hi⟩
  have h : ¬ ∀ y, D y → app p y = BOT := fun hall => live (hx p hall)
  obtain ⟨y, hy⟩ := not_forall.mp h
  obtain ⟨hd, hp⟩ := not_imp.mp hy
  have le := hi y (hull_of_mem hd) hp
  obtain ⟨q, hq, last⟩ := (peak y hd).2
  have ge := last x hx (fun eq => hq (le_antisymm ((app_mono le_rfl le).trans_eq eq)
    (embed_bot_le _)))
  exact (le_antisymm le ge) ▸ hd

/-- Impredicative membership using the zero sets of all decreasing tests. -/
def Invariant (z s x : Completion) := ∀ p, comp p s ≤ p → app p z = BOT → app p x = BOT

variable (z s : Completion)

theorem invariant_iff_hull : Invariant z s x ↔ Hull (fun y => ∃ n, run z s n = y) x := by
  constructor
  · intro h p hp
    have le : comp (Orbit.search s p) s ≤ Orbit.search s p := by
      apply le_of_app_le
      intro y
      rw [comp_apply, ← Orbit.shift_at]
      exact app_mono (map_closure_le (Orbit.shift s) p) le_rfl
    have zero : app (Orbit.search s p) z = BOT := by
      have e := Orbit.search_at s p (run z s) fun _ => rfl
      exact le_antisymm (e.le.trans (iSup_le fun n => (hp _ ⟨n, rfl⟩).le)) (embed_bot_le _)
    exact le_antisymm ((app_mono (le_closure (Orbit.shift s) p) le_rfl).trans_eq (h _ le zero))
      (embed_bot_le _)
  intro h p le hz
  apply h
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hz
  | succ n ih =>
    have step := app_mono le (le_refl (run z s n))
    rw [comp_apply] at step
    exact le_antisymm (step.trans_eq ih) (embed_bot_le _)

/-- A universal quantifier over all decreasing tests reduces to one comparison. -/
theorem invariant_iff_box : Invariant z s x ↔ app box x ≤ orbit z s :=
  (invariant_iff_hull z s).trans (hull_iff_box (orbit_enumerates z s))

theorem invariant_bottom : Invariant z s BOT :=
  fun _ _ hz => le_antisymm ((app_mono le_rfl (embed_bot_le z)).trans_eq hz) (embed_bot_le _)

/-- An alternative carrier uses only order, application and quantification.
The enumerator does not occur on either side of this characterization. -/
theorem observed_maximum_invariant_iff (hs : Selectable (fun y => ∃ n, run z s n = y)) :
    IsObservedMaximum (Invariant z s) x ↔ ∃ n, run z s n = x := by
  rw [show Invariant z s = Hull (fun y => ∃ n, run z s n = y) from
    funext fun _ => propext (invariant_iff_hull z s)]
  exact observed_maximum_hull_iff hs

end Hstar.Observation.Completion.Generation
