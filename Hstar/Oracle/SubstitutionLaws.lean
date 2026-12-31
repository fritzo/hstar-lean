module

public import Hstar.Oracle.ObserverNaturality
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.ObserverOrbit

/-! # Open application and the algebra of partial substitutions -/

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
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

def Preserves (r : Completion) :=
  ∀ g h, r ⋅ (S ⋅ g ⋅ h) = S ⋅ (r ⋅ g) ⋅ (r ⋅ h)

namespace Lax
variable (a : Lax r)
include a

theorem preserve : Preserves r := by
  intro g h
  apply ext_app
  intro x
  have b := a.binary
  nth_rw 1 [← a.shape]
  rw [at_point,subs_apply,subs_apply]
  have l (f : Completion) : r ⋅ f ⋅ x = r ⋅ BOT ⋅ x ⊔ f ⋅ (r ⋅ I ⋅ x) :=
    (congrArg (fun z => z ⋅ f ⋅ x) a.shape.symm).trans (at_point ..)
  rw [l g,l h]
  rcases dichotomy b x with k|k
  · simp only [k,sup_eq_right.mpr (embed_bot_le _)]
  simp only [k,sup_eq_left.mpr (le_embed_top _),top_apply]

theorem constants_le (x : Completion) : K ⋅ x ≤ r ⋅ (K ⋅ x) := by
  have j : K ⋅ x ◆ I = K ⋅ x := by apply ext_app; intro z; rw [comp_apply,identity_apply]
  apply le_of_app_le
  intro y
  have k := a.act (K ⋅ x) I y
  rw [k_apply]
  rwa [j,k_apply] at k

theorem compose (b : Lax t) : Lax (r ◆ t) := by
  apply lax_iff.mpr
  intro g h
  rw [comp_apply,comp_apply]
  exact (lax_iff.mp a ..).trans (app_mono le_rfl (lax_iff.mp b ..))

theorem strict : r ⋅ BOT = BOT ↔ r = L ⋅ (r ⋅ I) := by
  constructor
  · intro k
    apply ext_app
    intro g
    nth_rw 1 [← a.shape]
    rw [at_arg,k,sup_eq_right.mpr (embed_bot_le _),tran_apply]
    rfl
  intro h
  nth_rw 1 [h]
  apply ext_app
  intro x
  rw [tran_apply]
  exact (comp_apply ..).trans ((bot_apply _).trans (bot_apply _).symm)

theorem iterate (i : I ≤ r) : Code (V ⋅ r) := by
  have k : I ≤ r ⋅ I := (identity_apply _).ge.trans (app_mono i le_rfl)
  nth_rw 1 [← a.shape]
  rw [iteration k]
  exact guarded (closure_closed _) a.binary

end Lax

theorem preserves_iff : Lax r ↔ (∀ x, K ⋅ x ≤ r ⋅ (K ⋅ x)) ∧ Preserves r := by
  refine ⟨fun a => ⟨a.constants_le,a.preserve⟩,fun h => lax_iff.mpr ?_⟩
  intro g k
  have e (f : Completion) : g ◆ f = S ⋅ (K ⋅ g) ⋅ f := by
    apply ext_app; intro x; rw [comp_apply,subs_apply,k_apply]
  rw [e,e,h.2]
  exact app_mono (app_mono le_rfl (h.1 _)) le_rfl

theorem substitution_iff : U ⋅ r = r ↔ V ⋅ r = r ∧ Preserves r := by
  rw [nature,preserves_iff]
  exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k => ⟨k.1,fun _ => extensive k.1 _,k.2⟩⟩

theorem substitution_at (f g h : Completion) :
    U ⋅ f ⋅ (S ⋅ g ⋅ h) = S ⋅ (U ⋅ f ⋅ g) ⋅ (U ⋅ f ⋅ h) :=
  (classify_code _).lax.preserve ..

theorem Lax.commute (a : Lax r) (g : Completion) : r ◆ S ⋅ g = S ⋅ (r ⋅ g) ◆ r := by
  apply ext_app; intro h; rw [comp_apply,comp_apply,a.preserve]

end Domain
end Dependent
end Hstar.Observation.Completion
