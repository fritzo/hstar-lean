module

public import Hstar.KappaDomain.ExtChoice
public import Hstar.KappaDomain.ExtTypes

/-! # Boolean implication as order of restricted predicates -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

def toSemiE := K.toExt K.toSemi

theorem appE_toSemiE (b : K.ExtDomain) :
    K.appE K.toSemiE b = K.appE (K.appE b K.combI_E) ⊥ := by
  rw [toSemiE, K.appE_toExt, K.app_toSemi, combI_E, K.appE_closed, K.appE_toExt, K.val_botE]

theorem semiE_le_iff {b c : K.ExtDomain} (hb : b = K.combK_E ∨ b = K.combF_E)
    (hc : c = K.combK_E ∨ c = K.combF_E) :
    K.appE K.toSemiE b ≤ K.appE K.toSemiE c ↔ (b = K.combK_E → c = K.combK_E) := by
  have hn : ¬ K.combI_E ≤ ⊥ := by
    intro h
    have he := K.appE_combI K.combK_E
    rw [le_bot_iff.mp h, K.appE_bot] at he
    have hf := K.appE_combK K.combF_E K.combI_E
    rw [← he, K.appE_bot, K.appE_bot] at hf
    exact K.combK_E_ne_combF_E (he.symm.trans hf)
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [K.appE_toSemiE, K.appE_combK, K.appE_combF, Ne.symm K.combK_E_ne_combF_E,
      show K.combI_E ≠ ⊥ from fun h => hn h.le]

theorem implicationE_iff {A : Set K.ExtDomain} (ha : K.IsKappaSepE A)
    {p q : K.ExtDomain} (hp : K.TotalBoolE A p) (hq : K.TotalBoolE A q) :
    K.composeE K.toSemiE (K.appE (K.restrictOpE ha) p) ≤
      K.composeE K.toSemiE (K.appE (K.restrictOpE ha) q) ↔
      ∀ a ∈ A, K.appE p a = K.combK_E → K.appE q a = K.combK_E := by
  rw [K.le_iff_appE]
  constructor
  · intro h a ha'
    have he := h a
    rw [K.appE_combB, K.appE_combB, K.appE_restrictOpE_mem ha _ ha',
      K.appE_restrictOpE_mem ha _ ha'] at he
    exact (K.semiE_le_iff (hp a ha') (hq a ha')).mp he
  · intro h x
    rw [K.appE_combB, K.appE_combB, K.appE_toSemiE, K.appE_toSemiE,
      K.appE_restrictOpE, K.appE_restrictOpE, K.app_restrictOp ha, K.app_restrictOp ha]
    simp only [K.appE_toExt, K.app_extFun_eq, K.app_iUnion]
    apply K.app_mono_right K.extRetract
    apply Set.iUnion_mono
    intro a
    split
    · obtain ⟨a, b, hb, rfl⟩ := a
      have he := (K.semiE_le_iff (hp b hb) (hq b hb)).mpr (h b hb)
      rw [K.appE_toSemiE, K.appE_toSemiE] at he
      exact he
    · exact Set.Subset.refl _

end Hstar.KappaDomain.KappaCard
