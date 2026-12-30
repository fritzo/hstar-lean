module

public import Hstar.Oracle.SamplingSubstitution
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A single substitution law characterizes restrictions on separable inputs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

variable {D : Completion → Prop} {r x : Completion}

def discarded (r : Completion) := ruleStep Set.univ r (app r BOT)

namespace Substitution

variable (h : Substitution r)
include h

theorem discard (g : Completion) : app r (g ⊔ discarded r) = app r g := by
  rw [discarded,h.join_of g (h.residual BOT),sup_eq_left.mpr (embed_bot_le _)]

/-- A disagreement is undetectable even after a point selector and an
arbitrary continuation are applied to the two values. -/
theorem isolate (s : Selectable D) (d : Supported D r) (u : D x)
    {f g : Completion} (e : app r f = app r g) (n : ¬ app f x ≤ app g x) :
    app (discarded r) x = TOP := by
  obtain ⟨p,yes,no⟩ := s x u
  let a := annihilator (app g x)
  let q := comp (Orbit.shift a) p
  let v := app S q
  have k (b y : Completion) : app (app v b) y = app (app p y) (app a (app b y)) := by
    unfold v q
    rw [subs_apply,comp_apply,Orbit.shift_at]
  have good : app (app v f) x = TOP := by
    rw [k,yes,identity_apply]
    exact annihilator_apply_of_not_le n
  have bad : app r (app v g) ≤ app r BOT := by
    apply d
    intro y hy
    rw [k,bot_apply]
    by_cases he : y = x
    · subst y
      rw [yes,identity_apply]
      exact (annihilator_apply_of_le le_rfl).le
    rw [no y hy he,bot_apply]
  have m : app v f ≤ discarded r :=
    ruleStep_le.mp le_rfl _ (Set.mem_univ _) ((h.context e q).le.trans bad)
  exact le_antisymm (le_embed_top _) (good.ge.trans (app_mono m le_rfl))

theorem point (s : Selectable D) (d : Supported D r) (u : D x)
    (n : app (discarded r) x ≠ TOP) : Domain r x := by
  apply domain_iff.mpr
  intro f
  apply le_antisymm
  · by_contra he
    exact n (h.isolate s d u (h.idem f) he)
  by_contra he
  exact n (h.isolate s d u (h.idem f).symm he)

theorem restrict (s : Selectable D) (d : Supported D r) : Restriction r := by
  intro f g
  refine ⟨fun e _ p => Reads.atPoint p e, fun v => ?_⟩
  rw [← h.discard g]
  apply d
  intro x u
  rw [sup_app]
  by_cases n : app (discarded r) x = TOP
  · rw [n]
    exact (le_embed_top _).trans le_sup_right
  exact (v _ (h.point s d u n)).trans le_sup_left

end Substitution

theorem substitution_iff (s : Selectable D) (d : Supported D r) :
    Substitution r ↔ Restriction r :=
  ⟨fun h => h.restrict s d,Restriction.subst⟩

end Samples

end Hstar.Observation.Completion
