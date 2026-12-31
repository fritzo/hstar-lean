module

public import Hstar.Oracle.ObserverProduct
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverBound
import Hstar.Oracle.ObserverGuard
import Hstar.Oracle.SparseSeeds
import Hstar.Oracle.TestBand

/-! # A negative parameter is essential for dependent products

Even the constant family at the singleton bottom type prevents forming
products uniformly from just the two observer codes.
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
open Sparse

def one := restrict I D

theorem one_code : Code one := capped whole.closed name_bot (identity_apply _)

theorem one_iff : Has one x ↔ x = BOT := by
  rw [one,has_cap name_bot,identity_apply,and_iff_right rfl]
  exact ⟨fun k => le_antisymm k (embed_bot_le _),fun k => k.le⟩

theorem one_zero : one ⋅ BOT = D := by
  apply ext_app
  intro x
  rw [one,at_point,bot_apply,sup_eq_left.mpr (embed_bot_le _)]

theorem singleton (a : Code r) : Family r (K ⋅ one) :=
  ⟨a,fun {_} _ => by rw [k_apply]; exact one_code⟩

theorem narrow : one ⋅ D = D ∧ Section one (K ⋅ one) D := by
  constructor
  · rw [← one_zero,idempotent one_code.closed]
  intro x k
  rw [k_apply,one_iff,one_iff.mp k]
  exact name_bot.zero.mpr le_rfl

theorem wide : ¬ Section I (K ⋅ one) D := by
  intro k
  have i := k I (has_whole I)
  rw [k_apply,one_iff,name_bot.zero] at i
  exact bot_ne_id (le_antisymm (embed_bot_le _) i)

theorem no_uniform :
    ¬ ∃ g, ∀ r u, Code r → Names u (r ⋅ BOT) →
      g ⋅ r = pi r u (K ⋅ one) := by
  rintro ⟨g,k⟩
  have l : Names TOP (I ⋅ BOT) := by rw [identity_apply]; exact name_top
  have m : Names BOT (one ⋅ BOT) := by rw [one_zero]; exact name_bot
  have e := app_mono (le_refl g) ((whole.subtype one_code).mpr (fun x _ => has_whole x))
  rw [k _ _ whole l,k _ _ one_code m] at e
  have i := (((singleton whole).pi l).subtype ((singleton one_code).pi m)).mp e
  exact wide (((singleton whole).member l).mp (i D
    (((singleton one_code).member m).mpr narrow))).2

theorem no_supply :
    ¬ ∃ g, ∀ r, Code r → Names (r ⋅ BOT) (g ⋅ r) := by
  rintro ⟨g,k⟩
  have e := app_mono (le_refl g) ((whole.subtype one_code).mpr (fun x _ => has_whole x))
  have l := ((k _ one_code).dual (k _ whole)).mpr e
  rw [one_zero,identity_apply] at l
  have i := le_antisymm ((app_mono l (le_refl I)).trans_eq (bot_apply _)) (embed_bot_le _)
  exact bot_ne_id (le_antisymm (embed_bot_le _) (name_bot.zero.mp i))

end Domain
end Dependent
end Hstar.Observation.Completion
