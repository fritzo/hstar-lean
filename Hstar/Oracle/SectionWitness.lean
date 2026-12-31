module

public import Hstar.Oracle.FiberAction
public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiberRecursion

/-! # When a local postfixed point extends to a global one -/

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
namespace Source
variable (D : Source) {f g b c x : Completion}

/-- The admitted principal upper set has an exact zero/identity indicator. -/
def Visible (x : Completion) := ∃ t, t ⋅ x = I ∧
    ∀ y, D.Has y → t ⋅ y = BOT ∨ (x ≤ y ∧ t ⋅ y = I)

theorem least_visible (a : ∀ y, D.Has y → x ≤ y) : D.Visible x :=
  ⟨K ⋅ I,k_apply ..,fun y e => .inr ⟨a y e,k_apply ..⟩⟩

theorem visible_of_selector (t : Completion) (i : t ⋅ x = I)
    (d : ∀ y, D.Has y → x ≠ y → t ⋅ y = BOT) : D.Visible x := by
  refine ⟨t,i,fun y e => ?_⟩
  by_cases j : x = y
  · subst y
    exact .inr ⟨le_rfl,i⟩
  exact .inl (d y e j)

variable {D}
namespace Split
variable (s : D.Split)
include s

theorem extend (v : D.Visible x) (i : D.Has x) {z : Completion} (k : z ≤ b ⋅ x ⋅ z) :
    ∃ u, u ⋅ x = z ∧ u ≤ D.act b ⋅ u := by
  obtain ⟨t,j,a⟩ := v
  refine ⟨D.observe ⋅ keep t (K ⋅ z),?_,?_⟩
  · rw [s.at_member i,keep_apply,k_apply,j,identity_apply]
  rw [act_at,D.le_iff]
  intro y e
  rw [keep_apply b,s.at_member e,keep_apply,k_apply]
  rcases a y e with r|⟨m,r⟩
  · rw [r,bot_apply]
    exact embed_bot_le _
  rw [r,identity_apply]
  exact k.trans (app_mono (app_mono le_rfl m) le_rfl)

theorem fiber (h : UniqueFix (D.act b)) (i : D.Has x) (v : D.Visible x) :
    UniqueFix (b ⋅ x) := by
  apply UniqueFix.iff_upper.mpr
  intro z k
  obtain ⟨u,a,j⟩ := s.extend v i k
  have w := app_mono (h.upper j) (le_refl x)
  rwa [a,s.loop_at _ i] at w

theorem exact_unique (e : ∀ x, D.Has x → D.Visible x) :
    UniqueFix (D.act b) ↔ ∀ x, D.Has x → UniqueFix (b ⋅ x) :=
  ⟨fun h x i => s.fiber h i (e x i),s.unique⟩

end Split
end Source
end Dependent
end Hstar.Observation.Completion
