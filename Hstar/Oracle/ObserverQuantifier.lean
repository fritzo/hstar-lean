module

public import Hstar.Oracle.ObserverProduct
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.ObserverMembership

/-! # Products over arbitrary observer types with one negative name -/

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

def fails (q t : Completion) := q ◆ S ⋅ (C ⋅ t ⋅ BOT)

def product (r q t : Completion) := restrict (normalize r t) (fails q t)

variable (a : Family r t) (m : Names (r ⋅ BOT) q)

theorem Code.quantify (b : Code r) (l : Names (r ⋅ BOT) q) :
    q ⋅ f = BOT ↔ ∀ x, Has r x → f ⋅ x = BOT := by
  rw [l.zero,b.upper]
  simp only [bot_apply]
  exact ⟨fun k x i => le_antisymm (k x i) (embed_bot_le _),fun k x i => (k x i).le⟩

theorem Code.failure (b : Code r) (l : Names (r ⋅ BOT) q) :
    fails q t ⋅ f = BOT ↔ ∀ x, Has r x → t ⋅ x ⋅ BOT ⋅ (f ⋅ x) = BOT := by
  rw [fails,comp_apply,b.quantify l]
  simp only [subs_apply,tran_apply]

include m in
theorem fails_binary (t : Completion) : D ◆ (fails q t) = fails q t := by
  apply binary_of
  intro f
  rw [fails,comp_apply]
  exact dichotomy (names_iff.mp m).2.2 _

include a m

theorem Family.stable : fails q t ◆ normalize r t ≤ fails q t := by
  apply le_of_app_le
  intro f
  rw [comp_apply]
  rcases dichotomy (fails_binary m t) f with k|k
  · rw [k]
    apply Eq.le
    rw [a.base.failure m]
    intro x i
    rw [i.normalize a.base,← comp_apply,(a.fiber i).canonical.2]
    exact (a.base.failure m).mp k x i
  rw [k]
  exact le_embed_top _

theorem Family.product : Code (Domain.product r q t) :=
  restrict_code a.closed (fails_binary m t) (a.stable m)

theorem Family.contains : Has (Domain.product r q t) f ↔ r ⋅ f = f ∧ Section r t f := by
  rw [Domain.product,has_restrict,a.base.failure m,a.fix]
  constructor
  · exact fun h => ⟨h.2.1,fun x i => ⟨h.1 x i,h.2.2 x i⟩⟩
  exact fun h => ⟨fun x i => (h.2 x i).1,h.1,fun x i => (h.2 x i).2⟩

theorem Family.lam : Has (Domain.product r q t) (r ⋅ f) ↔ Section r t f := by
  rw [a.contains m,idempotent a.base.closed,and_iff_right rfl]
  constructor <;> intro h x i
  · have j := h x i
    rwa [i.eval a.base] at j
  rw [i.eval a.base]
  exact h x i

theorem Family.elim (k : Has (Domain.product r q t) f) (i : Has r x) : Has (t ⋅ x) (f ⋅ x) :=
  ((a.contains m).mp k).2 _ i

theorem Family.specialize (n : Names u (r ⋅ BOT)) :
    Domain.product r q t = Domain.pi r u t := by
  apply le_antisymm
  · rw [(a.product m).subtype (a.pi n)]
    exact fun x => (a.contains m).mpr ∘ (a.member n).mp
  rw [(a.pi n).subtype (a.product m)]
  exact fun x => (a.member n).mpr ∘ (a.contains m).mp

end Domain
end Dependent
end Hstar.Observation.Completion
