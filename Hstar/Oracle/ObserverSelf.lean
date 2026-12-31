module

public import Hstar.Oracle.ObserverUniverse
public import Hstar.Oracle.ObserverVariance
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.TestBand

/-! # A self-containing universe with an empty type

There is no code-valued endofunction family on raw codes. There is a
uniform choice of identity function even though the family is unavailable.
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
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I
open Sparse

def types := L ⋅ U

theorem types_code : Code types := lift_code codes

theorem self_types : Has types types := classify.mpr types_code

theorem has_empty : Has types TOP := classify.mpr empty

theorem types_name : Names TOP (types ⋅ BOT) := types_code.greatest.mp
  ⟨has_empty,fun _ _ => le_embed_top _⟩

theorem identity_family : Family types I := by
  refine ⟨types_code,fun {x} k => ?_⟩
  rw [identity_apply]
  exact classify.mp k

theorem all_empty : pi types TOP I = TOP := by
  rw [(identity_family.pi types_name).empty_iff]
  rintro ⟨f,k⟩
  have i := identity_family.apply types_name k has_empty
  rw [identity_apply] at i
  exact (empty.empty_iff.mp rfl) ⟨_,i⟩

theorem arrows (a : Code r) : Family r (K ⋅ r) := ⟨a,fun {_} _ => by rw [k_apply]; exact a⟩

theorem identity (a : Code r) (m : Names u (r ⋅ BOT)) :
    Has (pi r u (K ⋅ r)) (r ⋅ I) := by
  apply ((arrows a).abstract m).mpr
  intro x i
  rw [k_apply,identity_apply]
  exact i

def small := restrict I (Y ◆ SEMI)

theorem small_code : Code small := capped whole.closed name_id (identity_apply _)

theorem small_name : Names I (small ⋅ BOT) := by
  have e : small ⋅ BOT = Y ◆ SEMI := by
    apply ext_app
    intro x
    rw [small,at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]
  rw [e]
  exact name_id

theorem small_one : small ≤ one := by
  rw [small_code.subtype one_code]
  intro x i
  rw [one_iff.mp i,small,has_cap name_id,identity_apply]
  exact ⟨rfl,embed_bot_le _⟩

theorem no_endomorphism_family :
    ¬ ∃ g, ∀ r u, Code r → Names u (r ⋅ BOT) → g ⋅ r = pi r u (K ⋅ r) := by
  rintro ⟨g,k⟩
  have m : Names BOT (one ⋅ BOT) := by rw [one_zero]; exact name_bot
  have e := app_mono (le_refl g) small_one
  rw [k _ _ small_code small_name,k _ _ one_code m] at e
  have l := (((arrows small_code).pi small_name).subtype
    ((arrows one_code).pi m)).mp e _ (((arrows one_code).member m).mpr narrow)
  have h := (arrows small_code).apply small_name l (small_code.has_of_name small_name)
  rw [k_apply] at h
  have z := (small_code.greatest.mpr small_name).2 h
  rw [(name_bot.reject (y := I)).mpr (fun i => bot_ne_id
    (le_antisymm (embed_bot_le _) i))] at z
  exact top_ne_id (le_antisymm z (le_embed_top _))

end Domain
end Dependent
end Hstar.Observation.Completion
