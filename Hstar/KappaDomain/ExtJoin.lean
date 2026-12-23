module

public import Hstar.KappaDomain.ExtBasic

/-! # Distribution of application and derived combinators over binary joins -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u}) (f g x : K.ExtDomain)

theorem composeE_sup : K.composeE (f ⊔ g) x = K.composeE f x ⊔ K.composeE g x := by
  apply K.extE
  intro a
  rw [K.appE_combB, K.appE_sup, K.appE_sup, K.appE_combB, K.appE_combB]

theorem tranE_sup : K.tranE (f ⊔ g) x = K.tranE f x ⊔ K.tranE g x := by
  apply K.extE
  intro a
  rw [K.appE_combC, K.appE_sup, K.appE_sup, K.appE_sup, K.appE_combC, K.appE_combC]

theorem subsE_sup : K.subsE (f ⊔ g) x = K.subsE f x ⊔ K.subsE g x := by
  apply K.extE
  intro a
  rw [K.appE_combS, K.appE_sup, K.appE_sup, K.appE_sup, K.appE_combS, K.appE_combS]

theorem combK_E_sup : K.appE K.combK_E (f ⊔ g) =
    K.appE K.combK_E f ⊔ K.appE K.combK_E g := by
  apply K.extE
  intro a
  rw [K.appE_combK, K.appE_sup, K.appE_combK, K.appE_combK]

theorem combB_E_sup : K.appE K.combB_E (f ⊔ g) =
    K.appE K.combB_E f ⊔ K.appE K.combB_E g := by
  apply K.extE
  intro a
  rw [K.appE_sup]
  exact K.composeE_sup f g a

theorem combC_E_sup : K.appE K.combC_E (f ⊔ g) =
    K.appE K.combC_E f ⊔ K.appE K.combC_E g := by
  apply K.extE
  intro a
  rw [K.appE_sup]
  exact K.tranE_sup f g a

theorem combS_E_sup : K.appE K.combS_E (f ⊔ g) =
    K.appE K.combS_E f ⊔ K.appE K.combS_E g := by
  apply K.extE
  intro a
  rw [K.appE_sup]
  exact K.subsE_sup f g a

theorem combW_E_sup : K.appE K.combW_E (f ⊔ g) =
    K.appE K.combW_E f ⊔ K.appE K.combW_E g := by
  apply K.extE
  intro a
  rw [K.appE_combW, K.appE_sup, K.appE_sup, K.appE_sup, K.appE_combW, K.appE_combW]

theorem composeE_B_sup :
    K.composeE K.combB_E (f ⊔ g) = K.composeE K.combB_E f ⊔ K.composeE K.combB_E g := by
  apply K.extE
  intro a
  rw [K.appE_combB, K.appE_sup, K.combB_E_sup, K.appE_sup, K.appE_combB, K.appE_combB]

theorem composeE_S_sup_K :
    K.composeE K.combS_E (K.combK_E ⊔ f) = K.combB_E ⊔ K.composeE K.combS_E f := by
  apply K.extE
  intro a
  rw [K.appE_combB, K.appE_sup, K.combS_E_sup, K.appE_sup, K.appE_combB]
  congr 1
  apply K.extE
  intro b
  apply K.extE
  intro c
  change K.appE (K.subsE (K.appE K.combK_E a) b) c = K.appE (K.composeE a b) c
  rw [K.appE_combS, K.appE_combK, K.appE_combB]

end Hstar.KappaDomain.KappaCard
