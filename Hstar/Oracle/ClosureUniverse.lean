module

public import Hstar.Oracle.ObserverMembership
public import Hstar.Oracle.ObserverSectionClosure
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.ObserverOrbit
import Hstar.Oracle.TestBand
import Hstar.Oracle.UniqueProjection

/-! # A self-containing universe of Scott closures

The polymorphic choice of a member of every type has a least program,
namely the ordinary least fixed point operator. This universe cannot
interpret falsity by noninhabitation.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem above (f : Completion) : f ≤ V ⋅ f := by
  apply le_of_app_le
  intro x
  exact (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)

theorem reflect (i : V ⋅ t = t) : V ⋅ f ≤ t ↔ f ≤ t :=
  ⟨(above f).trans,fun k => (app_mono le_rfl k).trans_eq i⟩

theorem self : V ⋅ V = V := closure_of_extensive above fun x => (closure_closed x).le

def scott := L ⋅ V

theorem scott_code : Code scott := lift_code self

theorem scott_iff : Has scott x ↔ V ⋅ x = x := has_lift

theorem self_member : Has scott V := scott_iff.mpr self

theorem always_top (i : Has scott x) : x ⋅ TOP = TOP :=
  le_antisymm (le_embed_top _) (extensive (scott_iff.mp i) _)

theorem scott_fibers : Fibers scott I := by
  intro x h
  rw [identity_apply]
  exact scott_iff.mp h

/-- Families of Scott types are themselves Scott types under dependent
function formation, even over an empty observer domain. -/
theorem impredicative (a : Code r) (k : Maps r scott d) :
    Has scott (r ◆ S ⋅ d) := scott_iff.mpr
  (section_closed a (fun x i => scott_iff.mp (k x i)))

def polymorphic := scott ◆ S ⋅ I

theorem polymorphic_type : Has scott polymorphic :=
  scott_iff.mpr (section_closed scott_code scott_fibers)

theorem polymorphic_iff : polymorphic ⋅ f = f ↔
    f ◆ V = f ∧ ∀ c, V ⋅ c = c → c ⋅ (f ⋅ c) = f ⋅ c := by
  rw [polymorphic,section_iff scott_code scott_fibers]
  simp only [scott,has_lift,lift_at,identity_apply]

theorem polymorphic_Y : IsLeast {f | polymorphic ⋅ f = f} Y := by
  have k := section_least scott_code scott_fibers
  have e : scott ⋅ (S ⋅ I ⋅ BOT) = Y := by
    apply ext_app
    intro x
    rw [scott,lift_at,comp_apply,subs_apply,identity_apply,bot_apply,UniqueFix.closure_bot]
  rw [e] at k
  simpa only [polymorphic,section_iff scott_code scott_fibers] using k

theorem distinct_choices : polymorphic ⋅ TOP = TOP ∧ Y ≠ TOP := by
  refine ⟨always_top polymorphic_type,fun h => ?_⟩
  have e := Y_le (f := BOT) (x := BOT) (bot_apply _).le
  rw [h,top_apply] at e
  exact bot_ne_top (le_antisymm (embed_bot_le _) e)

end Domain
end Dependent
end Hstar.Observation.Completion
