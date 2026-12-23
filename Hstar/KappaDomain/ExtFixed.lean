module

public import Hstar.KappaDomain.ExtBasic
import Hstar.KappaDomain.ExtSeparated

/-! # Leastness versus the fixed-point equation in the retract -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

theorem appE_bot_le_fixed (f : K.ExtDomain) : K.appE f ⊥ ≤ K.appE K.combY_E f :=
  (K.appE_mono le_rfl bot_le).trans_eq (K.appE_combY_fix f)

theorem fixed_composeE (f g : K.ExtDomain) :
    K.appE K.combY_E (K.composeE f g) = K.appE f (K.appE K.combY_E (K.composeE g f)) := by
  have h (a b : K.ExtDomain) : K.appE a (K.appE b (K.appE K.combY_E (K.composeE a b))) =
      K.appE K.combY_E (K.composeE a b) :=
    (K.appE_combB _ _ _).symm.trans (K.appE_combY_fix _)
  apply le_antisymm
  · apply K.appE_combY_le
    rw [K.appE_combB, h]
  · refine (K.appE_mono le_rfl (K.appE_combY_le (p := K.appE g
      (K.appE K.combY_E (K.composeE f g))) ?_)).trans_eq (h f g)
    rw [K.appE_combB, h]

theorem fixed_composeE_self (f : K.ExtDomain) :
    K.appE K.combY_E (K.composeE f f) = K.appE K.combY_E f := by
  apply le_antisymm
  · apply K.appE_combY_le
    rw [K.appE_combB, K.appE_combY_fix, K.appE_combY_fix]
  · exact K.appE_combY_le (K.fixed_composeE f f).ge

open Classical in
/-- One atom suffices to test whether its closure lies below an argument. -/
private noncomputable def atomTest (b : K.Base) := K.toExt (K.lam fun x => if b ∈ x then {b} else ∅)

open Classical in
private theorem app_atomTest (b : K.Base) (x : K.ExtDomain) :
    K.appE (K.atomTest b) x = if b ∈ x.val then K.toExt {b} else ⊥ := by
  have hc : K.IsKappaCont (fun y => if b ∈ y then {b} else ∅) := by
    simpa using K.isKappaCont_step ⟨{b}, K.small_singleton b⟩ {b}
  rw [atomTest, K.appE_toExt, K.app_lam hc]
  split <;> rfl

private noncomputable def seed (f : K.ExtDomain) :=
  K.appE (K.atomTest K.baseZero) (K.appE f (K.toExt {K.baseZero}))

private lemma seed_le (f : K.ExtDomain) : K.seed f ≤ K.appE f (K.seed f) := by
  unfold seed
  rw [K.app_atomTest]
  split
  · rename_i h
    exact (K.app_mono_right K.extRetract (Set.singleton_subset_iff.mpr h)).trans_eq
      (K.appE f (K.toExt {K.baseZero})).property
  · exact bot_le

/-- The equation y f = f (y f) alone does not characterize Curry's Y.
Start iteration above a nonempty post-fixed point when its test succeeds. -/
theorem exists_other_fixed_operator :
    ∃ y : K.ExtDomain, y = K.subsE K.combI_E y ∧ y ≠ K.combY_E := by
  let boost := fun f => K.appE (K.appE K.combJ_E f) (K.appE K.combK_E (K.seed f))
  have hs : K.IsKappaContE K.seed :=
    K.contE_app (K.contE_const _) (K.contE_left _)
  have hc : K.IsKappaContE (fun f => K.appE K.combY_E (boost f)) :=
    K.contE_app (K.contE_const _) (K.contE_app (K.contE_right _)
      (K.contE_app (K.contE_const _) hs))
  let y := K.lamE _ hc
  have he (f) : K.appE f (K.appE y f) ⊔ K.seed f = K.appE y f := by
    have h := K.appE_combY_fix (boost f)
    rw [show K.appE y f = _ from K.appE_lamE hc f]
    unfold boost at h ⊢
    rw [K.appE_combJ, K.appE_sup, K.appE_combK] at h
    rw [K.appE_combJ]
    exact h
  refine ⟨y, K.extE ?_, ?_⟩
  · intro f
    rw [K.appE_combS, K.appE_combI]
    have h := (K.seed_le f).trans (K.appE_mono le_rfl (le_sup_right.trans (he f).le))
    exact (he f).symm.trans (sup_eq_left.mpr h)
  · intro h
    have hi := he K.combI_E
    rw [h, K.appE_combY_combI, K.appE_combI, bot_sup_eq, seed, K.appE_combI,
      K.app_atomTest] at hi
    have hm : K.baseZero ∈ (K.toExt {K.baseZero}).val :=
      K.le_app_extRetract _ (Set.mem_singleton _)
    rw [ite_eq_left hm] at hi
    rw [hi, K.val_botE] at hm
    exact hm

end Hstar.KappaDomain.KappaCard
