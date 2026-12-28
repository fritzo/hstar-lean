module

public import Hstar.Oracle.HornFamilies
public import Hstar.Oracle.BoundPairs
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Zero equations as parameters of Horn families -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "Z" => embed (Algebra.denote boundPairs)

theorem const_pair_iff (h x : Completion) : pair h (app K x) ≤ A ↔ app h x = BOT := by
  rw [pair_le_iff]
  constructor
  · intro he
    have hh := app_mono he (le_refl BOT)
    rw [comp_apply, k_apply, identity_apply] at hh
    exact le_antisymm hh (embed_bot_le _)
  intro he
  apply le_of_app_le
  intro y
  rw [comp_apply, k_apply, he]
  exact embed_bot_le _

theorem zero_pair_iff (h x : Completion) : pair h x ≤ Z ↔ app h x = BOT := by
  constructor
  · intro he
    have hh := app_mono he (le_refl I)
    rw [pair_at, identity_apply] at hh
    refine le_antisymm (hh.trans ((boundPairs_le_iff _ _).mpr ?_)) (embed_bot_le _)
    intro r y hy
    rw [identity_apply, hy]
  intro he
  rw [boundPairs_eq]
  exact le_iSup_of_le x (app_mono (app_mono le_rfl (le_annihilator_iff.mpr he)) le_rfl)

/-- With a named annihilator only the upper bound needs a name. -/
theorem order_pair_iff (x y : Completion) :
    pair (annihilator y) x ≤ Z ↔ x ≤ y := by
  rw [zero_pair_iff, annihilator_apply_eq_bot]

def zeroFamily : Family {p : Completion × Completion // app p.1 p.2 = BOT} where
  key p := pair p.val.1 p.val.2
  enum := comp Z curryConsumer
  spec f z := by
    rw [comp_apply, boundPairs_le_iff]
    simp only [curry_at]
    exact ⟨fun h p => h _ _ p.property, fun h r s hrs => h ⟨(r,s),hrs⟩⟩

/-- One observation certifies that the operation accepts every zero pair. -/
theorem zero_schema (f g : Completion) :
    app Z f ≤ app (embed (Algebra.denote Term.closure)) g ↔
      ∀ h x, app h x = BOT → ∀ t, app g t ≤ t → app (app (app f h) x) t ≤ t := by
  rw [boundPairs_le_iff]
  simp only [below_iff]

end Hstar.Observation.Completion.Horn
