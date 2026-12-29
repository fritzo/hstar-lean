module

public import Hstar.Oracle.GuardedGeneration
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pair.JoinObstruction

/-! # Type intersection enumerates words in two generators

Intersect the two closure conditions on callbacks. Evaluating the resulting
cast at the seed enumerates all finite words, even for nonlinear generators.
Joining the generators before lifting to callbacks is unsound.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation

local notation "BOT" => embed (⊥ : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "P" => embed (Algebra.denote Term.intersection)

/-- Reachability by either generator, with no freeness assumption. -/
inductive Word (z s t : Completion) : Completion → Prop where
  | nil : Word z s t z
  | left {x} : Word z s t x → Word z s t (app s x)
  | right {x} : Word z s t x → Word z s t (app t x)

def both (s t : Completion) := app (app P (Orbit.shift s)) (Orbit.shift t)
def words (z s t : Completion) := comp (app box z) (both s t)

variable {z s t x : Completion}

/-- A callback inhabits the intersection exactly when it decreases under
each of the two constructors. -/
theorem fixes_both (s t p : Completion) :
    app (both s t) p = p ↔ comp p s ≤ p ∧ comp p t ≤ p := by
  have eq (a) : app (Orbit.shift a) p = comp p a :=
    ext_app fun y => (Orbit.shift_at a p y).trans (comp_apply _ _ _).symm
  rw [both, intersection_apply]
  constructor
  · intro h
    have le := map_closure_le (Orbit.shift s ⊔ Orbit.shift t) p
    rwa [h, sup_app, eq, eq, sup_le_iff] at le
  intro h
  apply closure_fixed
  rwa [sup_app, eq, eq, sup_le_iff]

theorem word_le (p : Completion) (hx : Word z s t x) :
    app p x ≤ app (words z s t) p := by
  let q := app (both s t) p
  have hp : p ≤ q := by unfold q both; rw [intersection_apply]; exact le_closure _ _
  have inv : app (both s t) q = q := by
    unfold q both
    rw [intersection_apply]
    exact closure_fixed (map_closure_le _ _)
  obtain ⟨hl, hr⟩ := (fixes_both s t q).mp inv
  rw [words, comp_apply, box_at]
  refine (app_mono hp le_rfl).trans ?_
  change app q x ≤ app q z
  induction hx with
  | nil => exact le_rfl
  | left _ ih => exact (comp_apply _ _ _).ge.trans ((app_mono hl le_rfl).trans ih)
  | right _ ih => exact (comp_apply _ _ _).ge.trans ((app_mono hr le_rfl).trans ih)

theorem words_enumerate (z s t : Completion) : Enumerates (Word z s t) (words z s t) := by
  intro p
  refine le_antisymm ?_ (iSup_le fun i => word_le p i.property)
  let c := ⨆ i : {x // Word z s t x}, app p i.val
  let good := fun f => ∀ x, Word z s t x → app f x ≤ c
  let q := ⨆ f : {f // good f}, f.val
  have bounded : good q := by
    intro x hx
    unfold q
    rw [iSup_app_left]
    exact iSup_le fun f => f.property x hx
  have inc (f) (hf : good f) : f ≤ q := le_iSup_of_le ⟨f, hf⟩ le_rfl
  have hp : p ≤ q := inc p fun x hx => le_iSup_of_le ⟨x, hx⟩ le_rfl
  have le : app (both s t) p ≤ q := by
    rw [both, intersection_apply]
    apply closure_le hp
    rw [sup_app]
    apply sup_le
    · apply inc
      intro x hx
      rw [Orbit.shift_at]
      exact bounded _ (.left hx)
    apply inc
    intro x hx
    rw [Orbit.shift_at]
    exact bounded _ (.right hx)
  rw [words, comp_apply, box_at]
  exact (app_mono le le_rfl).trans (bounded z .nil)

/-- An explicit callback accepts a spurious result of joining before
lifting. Each generator is constant. -/
theorem join_before_shift_fails :
    ∃ z s t p, app (words z s t) p = BOT ∧ app (orbit z (s ⊔ t)) p ≠ BOT := by
  let l := embed Behavior.crossProbeLeft
  let r := embed Behavior.crossProbeRight
  let p := embed Behavior.selfApply
  refine ⟨l, app K l, app K r, p, ?_, ?_⟩
  · rw [words_enumerate]
    refine le_antisymm (iSup_le fun i => ?_) (embed_bot_le _)
    have left : app p l = BOT := by
      unfold p l
      rw [app_embed, Behavior.selfApply_apply, Behavior.crossProbeLeft_self]
    have right : app p r = BOT := by
      unfold p r
      rw [app_embed, Behavior.selfApply_apply, Behavior.crossProbeRight_self]
    obtain ⟨u, hu⟩ := i
    change app p u ≤ BOT
    cases hu with
    | nil => exact left.le
    | left _ => rw [k_apply, left]
    | right _ => rw [k_apply, right]
  intro eq
  have le : app p (run l (app K l ⊔ app K r) 1) ≤ BOT := by
    rw [orbit_at] at eq
    exact (le_iSup (fun n => app p (run l (app K l ⊔ app K r) n)) 1).trans_eq eq
  rw [run, sup_app, k_apply, k_apply] at le
  unfold p l r at le
  rw [← embed_sup, app_embed] at le
  exact Behavior.selfApply_join_ne_bot (embedding.injective (le_antisymm le (embed_bot_le _)))

end Hstar.Observation.Completion.Generation
