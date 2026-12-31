module

public import Hstar.Oracle.ObserverSection
public import Hstar.Oracle.SparseBound
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.ObserverMembership
import Hstar.Oracle.SparseSeeds

/-! # Dependent products with a named input bound -/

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
open Sparse

def check (t u : Completion) := t ⋅ u ⋅ BOT ◆ C ⋅ I ⋅ u

def pi (r u t : Completion) := restrict (normalize r t) (check t u)

theorem check_at (t u f : Completion) : check t u ⋅ f = t ⋅ u ⋅ BOT ⋅ (f ⋅ u) := by
  rw [check,comp_apply,tran_apply,identity_apply]

variable (a : Family r t) (m : Names u (r ⋅ BOT))

include a m in
theorem Family.pi : Code (Domain.pi r u t) := by
  have k := a.base.has_of_name m
  have b := a.fiber k
  apply restrict_code a.closed
  · apply binary_of
    intro f
    rw [check_at]
    exact dichotomy b.binary _
  apply le_of_app_le
  intro f
  rw [comp_apply,check_at,check_at,k.normalize a.base,← comp_apply,b.canonical.2]

include m in
theorem Code.detect (b : Code r) : check t u ⋅ f = BOT ↔
    ∀ x, Has r x → t ⋅ x ⋅ BOT ⋅ (f ⋅ x) = BOT := by
  rw [check_at,← field_at]
  constructor
  · intro z x i
    rw [← field_at]
    exact le_antisymm ((app_mono le_rfl ((b.greatest.mpr m).2 i)).trans_eq z) (embed_bot_le _)
  intro z
  rw [field_at,z _ (b.has_of_name m)]

include a m

theorem Family.member : Has (Domain.pi r u t) f ↔ r ⋅ f = f ∧ Section r t f := by
  rw [Domain.pi,has_restrict,a.base.detect m,a.fix]
  constructor
  · exact fun h => ⟨h.2.1,fun x i => ⟨h.1 x i,h.2.2 x i⟩⟩
  exact fun h => ⟨fun x i => (h.2 x i).1,h.1,fun x i => (h.2 x i).2⟩

theorem Family.abstract : Has (Domain.pi r u t) (r ⋅ f) ↔ Section r t f := by
  rw [a.member m,idempotent a.base.closed,and_iff_right rfl]
  constructor <;> intro h x i
  · have j := h x i
    rwa [i.eval a.base] at j
  rw [i.eval a.base]
  exact h x i

theorem Family.apply (k : Has (Domain.pi r u t) f) (i : Has r x) : Has (t ⋅ x) (f ⋅ x) :=
  ((a.member m).mp k).2 _ i

theorem Family.ext (l : Has (Domain.pi r u t) f) (h : Has (Domain.pi r u t) g) :
    f ≤ g ↔ ∀ x, Has r x → f ⋅ x ≤ g ⋅ x := by
  have e := a.base.order f g
  rwa [((a.member m).mp l).1,((a.member m).mp h).1] at e

theorem Family.maximum (n : Names v (t ⋅ u ⋅ BOT)) :
    Names (r ⋅ (K ⋅ v)) (Domain.pi r u t ⋅ BOT) := by
  have e : Domain.pi r u t ⋅ BOT = check t u := by
    apply ext_app
    intro f
    rw [Domain.pi,at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]
  rw [e]
  have i : r ⋅ (K ⋅ v) = r ⋅ BOT ⊔ K ⋅ v := by
    apply ext_app
    intro x
    rw [a.base.eval,k_apply,sup_app,k_apply]
  rw [i]
  exact m.arrow n

end Domain
end Dependent
end Hstar.Observation.Completion
