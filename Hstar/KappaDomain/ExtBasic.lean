module

public import Hstar.KappaDomain.Extensional
public import Hstar.KappaDomain.Combinators

/-! # Application, order, and least fixed points in the extensional retract -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

variable (K : KappaCard.{u})

instance : CompleteLattice K.ExtDomain := K.extClosure.gi.liftCompleteLattice

local notation "TOP" => Top.top

theorem toExt_val (a : K.ExtDomain) : K.toExt a.val = a := Subtype.ext a.property

theorem appE_toExt (f : K.Dom) (a : K.ExtDomain) :
    K.appE (K.toExt f) a = K.toExt (K.app f a.val) := by
  apply Subtype.ext
  change K.app (K.app K.extRetract f) a.val = _
  have h := K.app_extStep_app K.extRetract f a.val
  rw [K.extStep_extRetract_eq, a.property] at h
  exact h

theorem appE_mono {f g x y : K.ExtDomain} (hf : f ≤ g) (hx : x ≤ y) :
    K.appE f x ≤ K.appE g y := K.app_mono hf hx

theorem le_iff_appE {f g : K.ExtDomain} :
    f ≤ g ↔ ∀ x, K.appE f x ≤ K.appE g x := by
  refine ⟨fun h _ => K.appE_mono h le_rfl, fun h => ?_⟩
  change f.val ⊆ g.val
  rw [← f.property, ← g.property, K.app_extRetract_eq f.val, K.app_extRetract_eq g.val]
  exact K.lam_mono fun x => K.app_mono_right _ (h (K.toExt x))

theorem val_botE : (⊥ : K.ExtDomain).val = ∅ := K.app_extRetract_bot

theorem val_topE : (TOP : K.ExtDomain).val = Set.univ := rfl

theorem topE_not_le_bot : ¬ (TOP : K.ExtDomain) ≤ ⊥ := by
  intro h
  have he : (TOP : K.ExtDomain).val ⊆ (⊥ : K.ExtDomain).val := h
  rw [K.val_topE, K.val_botE] at he
  exact he (Set.mem_univ K.baseZero)

theorem toExt_bot : K.toExt ∅ = ⊥ := rfl

theorem toExt_top : K.toExt Set.univ = TOP := Subtype.ext K.app_extRetract_top

theorem toExt_sup (x y : K.Dom) : K.toExt (x ∪ y) = K.toExt x ⊔ K.toExt y := by
  apply le_antisymm
  · have h : x ∪ y ⊆ (K.toExt x ⊔ K.toExt y).val :=
      Set.union_subset ((K.le_app_extRetract x).trans (show K.toExt x ≤ K.toExt x ⊔ K.toExt y from le_sup_left))
        ((K.le_app_extRetract y).trans (show K.toExt y ≤ K.toExt x ⊔ K.toExt y from le_sup_right))
    exact (K.app_mono_right K.extRetract h).trans_eq (K.toExt x ⊔ K.toExt y).property
  · exact sup_le (K.app_mono_right _ Set.subset_union_left)
      (K.app_mono_right _ Set.subset_union_right)

theorem appE_sup (f g x : K.ExtDomain) :
    K.appE (f ⊔ g) x = K.appE f x ⊔ K.appE g x := by
  have h := K.toExt_sup f.val g.val
  rw [K.toExt_val, K.toExt_val] at h
  rw [← h, K.appE_toExt, K.app_union_left, K.toExt_sup]
  exact congrArg₂ (· ⊔ ·) (K.toExt_val (K.appE f x)) (K.toExt_val (K.appE g x))

theorem appE_bot (x : K.ExtDomain) : K.appE ⊥ x = ⊥ := by
  rw [← K.toExt_bot, K.appE_toExt, K.app_bot_left]

theorem appE_top (x : K.ExtDomain) : K.appE TOP x = TOP := by
  rw [← K.toExt_top, K.appE_toExt, K.app_top_left]

def combI_E := K.toExt K.combI
def combK_E := K.toExt K.combK
def combF_E := K.toExt K.combF
def combS_E := K.toExt K.combS
def combB_E := K.toExt K.combB
def combC_E := K.toExt K.combC
def combJ_E := K.toExt K.combJ
def combY_E := K.toExt K.combY

theorem appE_combI (x : K.ExtDomain) : K.appE K.combI_E x = x := by
  rw [combI_E, K.appE_toExt, K.app_combI, K.toExt_val]

theorem appE_combK (x y : K.ExtDomain) : K.appE (K.appE K.combK_E x) y = x := by
  rw [combK_E, K.appE_toExt, K.appE_toExt, K.app_combK, K.toExt_val]

theorem appE_combF (x y : K.ExtDomain) : K.appE (K.appE K.combF_E x) y = y := by
  rw [combF_E, K.appE_toExt, K.appE_toExt, K.app_combF, K.toExt_val]

theorem appE_combJ (x y : K.ExtDomain) : K.appE (K.appE K.combJ_E x) y = x ⊔ y := by
  rw [combJ_E, K.appE_toExt, K.appE_toExt, K.app_combJ, K.toExt_sup, K.toExt_val, K.toExt_val]

def composeE (f g : K.ExtDomain) := K.appE (K.appE K.combB_E f) g
def tranE (f g : K.ExtDomain) := K.appE (K.appE K.combC_E f) g
def subsE (f g : K.ExtDomain) := K.appE (K.appE K.combS_E f) g
def combW_E := K.appE (K.appE K.combC_E K.combS_E) K.combI_E

-- Keep the conventional single-letter combinator separate from the domain
-- subscript E in the public names (for example, combS_E denotes S in the retract).
attribute [nolint defsWithUnderscore] combI_E combK_E combF_E combS_E combB_E combC_E
  combJ_E combY_E combW_E

theorem appE_combB (f g x : K.ExtDomain) :
    K.appE (K.composeE f g) x = K.appE f (K.appE g x) := by
  rw [composeE, combB_E, K.appE_toExt, K.appE_toExt, K.appE_toExt, K.app_combB, K.app_compose]
  exact K.toExt_val (K.appE f (K.appE g x))

theorem appE_combC (f g x : K.ExtDomain) :
    K.appE (K.tranE f g) x = K.appE (K.appE f x) g := by
  rw [tranE, combC_E, K.appE_toExt, K.appE_toExt, K.appE_toExt, K.app_combC]
  exact K.toExt_val (K.appE (K.appE f x) g)

theorem appE_combS (f g x : K.ExtDomain) :
    K.appE (K.subsE f g) x = K.appE (K.appE f x) (K.appE g x) := by
  rw [subsE, combS_E, K.appE_toExt, K.appE_toExt, K.appE_toExt, K.app_combS]
  exact K.toExt_val (K.appE (K.appE f x) (K.appE g x))

theorem appE_combW (f x : K.ExtDomain) :
    K.appE (K.appE K.combW_E f) x = K.appE (K.appE f x) x := by
  change K.appE (K.appE (K.tranE K.combS_E K.combI_E) f) x = _
  rw [K.appE_combC]
  exact (K.appE_combS f K.combI_E x).trans (by rw [K.appE_combI])

theorem appE_closed (f : K.ExtDomain) (x : K.Dom) :
    K.appE f (K.toExt x) = K.toExt (K.app f.val x) := by
  apply Subtype.ext
  have h := K.app_extStep_app K.extRetract f.val x
  rw [K.extStep_extRetract_eq, f.property] at h
  change K.app f.val (K.app K.extRetract x) = K.app K.extRetract (K.app f.val x)
  rw [h, K.app_extRetract_idem]
  exact (K.app_mem_extDomain f (K.toExt x)).symm

theorem appE_combY_fix (f : K.ExtDomain) :
    K.appE f (K.appE K.combY_E f) = K.appE K.combY_E f := by
  rw [combY_E, K.appE_toExt, K.appE_closed, K.app_combY_fix]

theorem appE_combY_le {f p : K.ExtDomain} (h : K.appE f p ≤ p) :
    K.appE K.combY_E f ≤ p := by
  rw [combY_E, K.appE_toExt]
  exact (K.app_mono_right K.extRetract (K.app_combY_le_of_prefix f.val p.val h)).trans_eq p.property

theorem appE_combY_eq_lfp (f : K.ExtDomain) :
    K.appE K.combY_E f = OrderHom.lfp (⟨K.appE f, fun _ _ => K.appE_mono le_rfl⟩ :
      K.ExtDomain →o K.ExtDomain) := by
  let F : K.ExtDomain →o K.ExtDomain := ⟨K.appE f, fun _ _ => K.appE_mono le_rfl⟩
  exact le_antisymm (K.appE_combY_le F.map_lfp.le) (F.lfp_le (K.appE_combY_fix f).le)

theorem appE_combY_combI : K.appE K.combY_E K.combI_E = ⊥ :=
  le_bot_iff.mp (K.appE_combY_le (K.appE_combI _).le)

theorem combJ_E_eq : K.combJ_E = K.combK_E ⊔ K.combF_E := by
  apply K.extE
  intro a
  apply K.extE
  intro b
  rw [K.appE_combJ, K.appE_sup, K.appE_sup, K.appE_combK, K.appE_combF]

variable {K} {f g : K.ExtDomain}

theorem reflect_top (h : TOP ≤ K.appE f ⊥) : TOP ≤ f := by
  apply K.le_iff_appE.mpr
  intro x
  rw [K.appE_top]
  exact h.trans (K.appE_mono le_rfl bot_le)

theorem reflect_bot (h : K.appE f TOP ≤ ⊥) : f ≤ ⊥ := by
  apply K.le_iff_appE.mpr
  intro x
  rw [K.appE_bot]
  exact (K.appE_mono le_rfl le_top).trans h

theorem compose_reflect_top (h : TOP ≤ K.composeE f g) (hg : K.appE g ⊥ ≤ ⊥) : TOP ≤ f := by
  have hx := K.le_iff_appE.mp h ⊥
  rw [K.appE_top, K.appE_combB, le_bot_iff.mp hg] at hx
  exact reflect_top hx

theorem subs_reflect_top (h : TOP ≤ K.subsE f g) (hg : K.appE g ⊥ ≤ ⊥) : TOP ≤ f := by
  have hx := K.le_iff_appE.mp h ⊥
  rw [K.appE_top, K.appE_combS, le_bot_iff.mp hg] at hx
  exact reflect_top (reflect_top hx)

theorem tran_reflect_top (h : TOP ≤ K.tranE f ⊥) : TOP ≤ f := by
  have hx := K.le_iff_appE.mp h ⊥
  rw [K.appE_top, K.appE_combC] at hx
  exact reflect_top (reflect_top hx)

theorem w_reflect_top (h : TOP ≤ K.appE K.combW_E f) : TOP ≤ f := by
  have hx := K.le_iff_appE.mp h ⊥
  rw [K.appE_top, K.appE_combW] at hx
  exact reflect_top (reflect_top hx)

theorem compose_reflect_bot (h : K.composeE f g ≤ ⊥) (hg : TOP ≤ K.appE g TOP) : f ≤ ⊥ := by
  have hx := K.le_iff_appE.mp h TOP
  rw [K.appE_bot, K.appE_combB, top_le_iff.mp hg] at hx
  exact reflect_bot hx

theorem subs_reflect_bot (h : K.subsE f g ≤ ⊥) (hg : TOP ≤ K.appE g TOP) : f ≤ ⊥ := by
  have hx := K.le_iff_appE.mp h TOP
  rw [K.appE_bot, K.appE_combS, top_le_iff.mp hg] at hx
  exact reflect_bot (reflect_bot hx)

theorem tran_reflect_bot (h : K.tranE f TOP ≤ ⊥) : f ≤ ⊥ := by
  have hx := K.le_iff_appE.mp h TOP
  rw [K.appE_bot, K.appE_combC] at hx
  exact reflect_bot (reflect_bot hx)

theorem w_reflect_bot (h : K.appE K.combW_E f ≤ ⊥) : f ≤ ⊥ := by
  have hx := K.le_iff_appE.mp h TOP
  rw [K.appE_bot, K.appE_combW] at hx
  exact reflect_bot (reflect_bot hx)

end Hstar.KappaDomain.KappaCard
