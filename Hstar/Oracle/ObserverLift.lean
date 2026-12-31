module

public import Hstar.Oracle.ObserverProduct
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverIntersection
import Hstar.Oracle.ObserverOrbit

/-! # Ordinary Scott types inside observer types -/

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

theorem lift_at (c f : Completion) : L ⋅ c ⋅ f = f ◆ c := tran_apply ..

theorem lift_eq (c : Completion) : L ⋅ c = restrict c BOT := by
  apply ext_app
  intro f
  rw [lift_at,at_arg,sup_eq_right.mpr (embed_bot_le _)]

theorem lift_code (i : V ⋅ c = c) : Code (L ⋅ c) := by
  rw [lift_eq]
  apply restrict_code i
  · apply binary_of
    intro x
    exact .inl (bot_apply _)
  apply le_of_app_le
  intro x
  rw [comp_apply,bot_apply,bot_apply]

theorem has_lift : Has (L ⋅ c) x ↔ c ⋅ x = x := by
  rw [lift_eq,has_restrict,bot_apply,and_iff_right rfl]

theorem lift_order : L ⋅ c ≤ L ⋅ d ↔ c ≤ d := by
  refine ⟨fun k => ?_,fun k => app_mono le_rfl k⟩
  have h := app_mono k (le_refl I)
  rw [lift_at,lift_at] at h
  apply le_of_app_le
  intro x
  have e := app_mono h (le_refl x)
  rwa [comp_apply,comp_apply,identity_apply,identity_apply] at e

theorem lift_iteration (e : I ≤ c) : V ⋅ (L ⋅ c) = L ⋅ (V ⋅ c) := by
  rw [lift_eq,iteration e,guard,lift_eq]
  have k : BOT ◆ V ⋅ c = BOT := by
    apply ext_app
    intro x; rw [comp_apply,bot_apply,bot_apply]
  rw [k]

theorem Code.ext (a : Code r) (b : Code t) (h : ∀ x, Has r x ↔ Has t x) : r = t :=
  le_antisymm ((a.subtype b).mpr (fun x => (h x).mpr)) ((b.subtype a).mpr (fun x => (h x).mp))

theorem lift_inter (i : V ⋅ c = c) (j : V ⋅ d = d) :
    P ⋅ (L ⋅ c) ⋅ (L ⋅ d) = L ⋅ (P ⋅ c ⋅ d) := by
  rw [intersection_apply c d]
  apply ((lift_code i).inter (lift_code j)).ext (lift_code (closure_closed _))
  intro x
  rw [(lift_code i).has_inter (lift_code j),has_lift,has_lift,has_lift]
  constructor
  · rintro ⟨a,b⟩
    apply closure_fixed
    rw [sup_app,a,b,sup_idem]
  intro a
  have e := map_closure_le (c ⊔ d) x
  rw [a,sup_app,sup_le_iff] at e
  exact ⟨le_antisymm e.1 (extensive i x),le_antisymm e.2 (extensive j x)⟩

theorem lifted (a : Code r) (h : ∀ x, Has r x → V ⋅ (d ⋅ x) = d ⋅ x) :
    Family r (L ◆ d) := by
  refine ⟨a,fun {x} i => ?_⟩
  rw [comp_apply]
  exact lift_code (h _ i)

theorem raw (r d : Completion) : normalize r (L ◆ d) = r ◆ S ⋅ d := by
  have k : C ⋅ (L ◆ d) ⋅ I = d := by
    apply ext_app
    intro x
    rw [tran_apply,comp_apply,lift_at]
    apply ext_app
    intro y
    rw [comp_apply,identity_apply]
  rw [normalize,k]

theorem lifted_pi (r u d : Completion) : pi r u (L ◆ d) = L ⋅ (r ◆ S ⋅ d) := by
  have i : check (L ◆ d) u = BOT := by
    apply ext_app
    intro f
    rw [check_at,comp_apply,lift_at,comp_apply,bot_apply,bot_apply]
  rw [pi,raw,i,lift_eq]

end Domain
end Dependent
end Hstar.Observation.Completion
