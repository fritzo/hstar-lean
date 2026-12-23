module

public import Hstar.KappaDomain.Basic
public import Mathlib.Order.Closure

/-!
# Extensional beta-eta retract of Scott's P(kappa)

Inside `P(kappa)`, we define the extensional closure retraction `E` as the
least fixed point of
`Psi'(e) = FUN ⊔ Psi(e) ⊔ comp(e, e)`
where `FUN = λ f x. f x`, `Psi(e) = λ f x. e (f (e x))`, and
`comp(e, e) = λ f. e (e f)`.

Including `comp(e, e)` in `Psi'` closes over limit ordinals of cofinality `< κ`
(where `app` is `κ`-continuous rather than `ω`-continuous), yielding:
- `x ⊆ app E x` (extensive)
- `app E (app E x) = app E x` (idempotent closure operator)
- `Psi E = E` (exact extensional fixed point)
- `app E ∅ = ∅` and `app E K ≠ app E F` (nontrivial)

Its fixed-point retract `ExtDomain K := { x : K.Dom // K.app K.extRetract x = x }`
is a nontrivial `CompleteLattice` model of the untyped `λ`-calculus satisfying
both exact `β`-reduction and full untyped `η`-extensionality.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

open Cardinal Ordinal

universe u

/-- Eta-projection `FUN = λ f x. f x`. -/
def combFun (K : KappaCard.{u}) : K.Dom :=
  K.lam (fun f => K.lam (fun x => K.app f x))

lemma app_combFun (K : KappaCard.{u}) (f : K.Dom) :
    K.app K.combFun f = K.lam (fun x => K.app f x) := by
  apply K.app_lam
  exact K.isKappaCont_lam (fun x => K.isKappaCont_app_left x)

lemma le_app_combFun (K : KappaCard.{u}) (f : K.Dom) : f ⊆ K.app K.combFun f := by
  rw [K.app_combFun]
  intro g hg
  rcases heq : K.code.symm g with ⟨e, b⟩
  have hg' : g = K.code (e, b) := K.code.symm_apply_eq.mp heq
  rw [hg', K.mem_lam_code]
  exact ⟨e, Set.Subset.rfl, hg' ▸ hg⟩

lemma app_combFun_app (K : KappaCard.{u}) (f x : K.Dom) :
    K.app (K.app K.combFun f) x = K.app f x := by
  rw [K.app_combFun]
  exact K.app_lam (K.isKappaCont_app_right f) x

lemma app_combFun_bot (K : KappaCard.{u}) : K.app K.combFun ∅ = ∅ := by
  rw [K.app_combFun]
  ext g
  simp [lam, K.app_bot_left]

/-- Extensionality step operator `Psi(e) = λ f x. e (f (e x))`. -/
def extStep (K : KappaCard.{u}) (e : K.Dom) : K.Dom :=
  K.lam (fun f => K.lam (fun x => K.app e (K.app f (K.app e x))))

lemma app_extStep (K : KappaCard.{u}) (e f : K.Dom) :
    K.app (K.extStep e) f = K.lam (fun x => K.app e (K.app f (K.app e x))) := by
  apply K.app_lam
  refine K.isKappaCont_lam (fun x => ?_)
  exact K.isKappaCont_comp (K.isKappaCont_app_right e) (K.isKappaCont_app_left (K.app e x))

lemma app_extStep_app (K : KappaCard.{u}) (e f x : K.Dom) :
    K.app (K.app (K.extStep e) f) x = K.app e (K.app f (K.app e x)) := by
  rw [K.app_extStep]
  apply K.app_lam
  exact K.isKappaCont_comp (K.isKappaCont_app_right e)
    (K.isKappaCont_comp (K.isKappaCont_app_right f) (K.isKappaCont_app_right e))

lemma extStep_mono (K : KappaCard.{u}) : Monotone K.extStep := by
  intro e1 e2 he
  refine K.lam_mono (fun f => K.lam_mono (fun x => ?_))
  exact K.app_mono he (K.app_mono_right f (K.app_mono_left x he))

lemma combFun_le_extStep_combFun (K : KappaCard.{u}) :
    K.combFun ⊆ K.extStep K.combFun := by
  refine K.lam_mono (fun f => K.lam_mono (fun x => ?_))
  exact (K.app_mono_right f (K.le_app_combFun x)).trans (K.le_app_combFun _)

/-- Self-composition operator `comp(e, e) = λ f. e (e f)`. -/
def selfComp (K : KappaCard.{u}) (e : K.Dom) : K.Dom :=
  K.lam (fun f => K.app e (K.app e f))

lemma app_selfComp (K : KappaCard.{u}) (e f : K.Dom) :
    K.app (K.selfComp e) f = K.app e (K.app e f) := by
  apply K.app_lam
  exact K.isKappaCont_comp (K.isKappaCont_app_right e) (K.isKappaCont_app_right e)

lemma selfComp_mono (K : KappaCard.{u}) : Monotone K.selfComp := by
  intro e1 e2 he
  refine K.lam_mono (fun f => ?_)
  exact K.app_mono he (K.app_mono_left f he)

/-- Monotone generator `Psi'(e) = FUN ∪ Psi(e) ∪ comp(e, e)`. -/
def extGen (K : KappaCard.{u}) : K.Dom →o K.Dom where
  toFun e := K.combFun ∪ K.extStep e ∪ K.selfComp e
  monotone' _ _ h :=
    Set.union_subset_union
      (Set.union_subset_union Set.Subset.rfl (K.extStep_mono h))
      (K.selfComp_mono h)

/-- Scott's extensional closure retraction `E := lfp Psi'`. -/
def extRetract (K : KappaCard.{u}) : K.Dom :=
  OrderHom.lfp K.extGen

lemma extRetract_unfold (K : KappaCard.{u}) :
    K.combFun ∪ K.extStep K.extRetract ∪ K.selfComp K.extRetract = K.extRetract :=
  OrderHom.map_lfp K.extGen

lemma combFun_le_extRetract (K : KappaCard.{u}) : K.combFun ⊆ K.extRetract := by
  conv_rhs => rw [← K.extRetract_unfold]
  exact Set.subset_union_left.trans Set.subset_union_left

lemma extStep_extRetract_le (K : KappaCard.{u}) : K.extStep K.extRetract ⊆ K.extRetract := by
  conv_rhs => rw [← K.extRetract_unfold]
  exact Set.subset_union_right.trans Set.subset_union_left

lemma selfComp_extRetract_le (K : KappaCard.{u}) : K.selfComp K.extRetract ⊆ K.extRetract := by
  conv_rhs => rw [← K.extRetract_unfold]
  exact Set.subset_union_right

/-- `app E` is extensive: `x ⊆ app E x`. -/
theorem le_app_extRetract (K : KappaCard.{u}) (x : K.Dom) : x ⊆ K.app K.extRetract x :=
  (K.le_app_combFun x).trans (K.app_mono_left x K.combFun_le_extRetract)

/-- `app E` is idempotent: `app E (app E x) = app E x`. -/
theorem app_extRetract_idem (K : KappaCard.{u}) (x : K.Dom) :
    K.app K.extRetract (K.app K.extRetract x) = K.app K.extRetract x := by
  apply Set.Subset.antisymm
  · rw [← K.app_selfComp]
    exact K.app_mono_left x K.selfComp_extRetract_le
  · exact K.le_app_extRetract (K.app K.extRetract x)

/-- `E` is an exact fixed point of `extStep`: `extStep E = E`. -/
theorem extStep_extRetract_eq (K : KappaCard.{u}) :
    K.extStep K.extRetract = K.extRetract := by
  apply Set.Subset.antisymm K.extStep_extRetract_le
  apply OrderHom.lfp_le K.extGen
  change K.combFun ∪ K.extStep (K.extStep K.extRetract) ∪ K.selfComp (K.extStep K.extRetract) ⊆
    K.extStep K.extRetract
  refine Set.union_subset (Set.union_subset ?_ ?_) ?_
  · exact K.combFun_le_extStep_combFun.trans (K.extStep_mono K.combFun_le_extRetract)
  · exact K.extStep_mono K.extStep_extRetract_le
  · refine K.lam_mono (fun f => ?_)
    rw [K.app_extStep, K.app_extStep]
    refine K.lam_mono (fun x => ?_)
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right f) (K.isKappaCont_app_right K.extRetract)))]
    rw [K.app_extRetract_idem, K.app_extRetract_idem]

/-- Exact unfolding of `app E f`. -/
theorem app_extRetract_eq (K : KappaCard.{u}) (f : K.Dom) :
    K.app K.extRetract f =
      K.lam (fun x => K.app K.extRetract (K.app f (K.app K.extRetract x))) := by
  conv_lhs => rw [← K.extStep_extRetract_eq]
  exact K.app_extStep K.extRetract f

/-- Strict upper bound `M = λ f. if f = ∅ then ∅ else univ` proving `app E ∅ = ∅`. -/
private def strictTop (K : KappaCard.{u}) : K.Dom :=
  K.lam (fun f => if f = ∅ then ∅ else Set.univ)

private lemma isKappaCont_strictTop (K : KappaCard.{u}) :
    K.IsKappaCont (fun f => if f = ∅ then ∅ else Set.univ) := by
  intro x b
  constructor
  · intro hb
    by_cases hx : x = ∅
    · simp [hx] at hb
    · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hx
      refine ⟨⟨{a}, K.small_singleton a⟩, Set.singleton_subset_iff.mpr ha, ?_⟩
      simp
  · rintro ⟨e, hex, hb⟩
    by_cases hx : x = ∅
    · subst hx
      have he : e.1 = ∅ := Set.subset_empty_iff.mp hex
      simp [he] at hb
    · simp [hx]

private lemma app_strictTop_bot (K : KappaCard.{u}) : K.app K.strictTop ∅ = ∅ := by
  rw [strictTop, K.app_lam K.isKappaCont_strictTop]
  simp

private lemma le_strictTop_of_app_bot (K : KappaCard.{u}) {f : K.Dom}
    (hf : K.app f ∅ = ∅) (hlam : f = K.lam (K.app f)) : f ⊆ K.strictTop := by
  rw [hlam]
  refine K.lam_mono (fun x => ?_)
  by_cases hx : x = ∅
  · subst hx
    simp [hf]
  · simp [hx]

/-- `app E ∅ = ∅`, proving the extensional retract is nontrivial. -/
theorem app_extRetract_bot (K : KappaCard.{u}) : K.app K.extRetract ∅ = ∅ := by
  have hle : K.extRetract ⊆ K.strictTop := by
    apply OrderHom.lfp_le K.extGen
    change K.combFun ∪ K.extStep K.strictTop ∪ K.selfComp K.strictTop ⊆ K.strictTop
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · refine K.lam_mono (fun x => ?_)
      by_cases hx : x = ∅
      · subst hx
        simp [K.app_bot_left, K.lam_bot]
      · simp [hx]
    · refine K.lam_mono (fun x => ?_)
      by_cases hx : x = ∅
      · subst hx
        simp [K.app_bot_left, K.app_strictTop_bot, K.lam_bot]
      · simp [hx]
    · refine K.lam_mono (fun x => ?_)
      by_cases hx : x = ∅
      · subst hx
        simp [K.app_strictTop_bot]
      · simp [hx]
  exact Set.subset_empty_iff.mp ((K.app_mono_left ∅ hle).trans K.app_strictTop_bot.le)

theorem app_extRetract_top (K : KappaCard.{u}) : K.app K.extRetract Set.univ = Set.univ :=
  Set.univ_subset_iff.mp (K.le_app_extRetract Set.univ)

/-- `E K ≠ E F`: the extensional retract separates Booleans. -/
theorem app_extRetract_combK_ne_combF (K : KappaCard.{u}) :
    K.app K.extRetract K.combK ≠ K.app K.extRetract K.combF := by
  intro heq
  have h1 : K.app (K.app (K.app K.extRetract K.combK) Set.univ) ∅ = Set.univ := by
    rw [K.app_extRetract_eq K.combK]
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right K.combK) (K.isKappaCont_app_right K.extRetract)))]
    rw [K.app_extRetract_top]
    rw [K.app_extRetract_eq (K.app K.combK Set.univ)]
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right (K.app K.combK Set.univ))
        (K.isKappaCont_app_right K.extRetract)))]
    rw [K.app_combK, K.app_extRetract_top]
  have h2 : K.app (K.app (K.app K.extRetract K.combF) Set.univ) ∅ = ∅ := by
    rw [K.app_extRetract_eq K.combF]
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right K.combF) (K.isKappaCont_app_right K.extRetract)))]
    rw [K.app_extRetract_top]
    rw [K.app_extRetract_eq (K.app K.combF Set.univ)]
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right (K.app K.combF Set.univ))
        (K.isKappaCont_app_right K.extRetract)))]
    rw [K.app_combF, K.app_extRetract_bot, K.app_extRetract_bot]
  rw [heq] at h1
  have hne : (Set.univ : Set K.Base) ≠ ∅ := by
    intro h
    have : K.κ = 0 := by
      rw [← K.mk_base]
      simpa using congrArg (fun s : Set K.Base => #s) h
    exact K.pos.ne' this
  exact hne (h1.symm.trans h2)

/-! ### The extensional retract `ExtDomain K` -/

/-- `app E` bundled as a `ClosureOperator` on `K.Dom`. -/
def extClosure (K : KappaCard.{u}) : ClosureOperator K.Dom :=
  ClosureOperator.mk' (K.app K.extRetract) (K.app_mono_right K.extRetract)
    K.le_app_extRetract (fun x => (K.app_extRetract_idem x).le)

/-- The extensional `β η` retract of `P(κ)`. -/
abbrev ExtDomain (K : KappaCard.{u}) : Type u := K.extClosure.Closeds

/-- Projection from `P(κ)` into `ExtDomain K`. -/
def toExt (K : KappaCard.{u}) (x : K.Dom) : K.ExtDomain :=
  ⟨K.app K.extRetract x, K.app_extRetract_idem x⟩

lemma app_mem_extDomain (K : KappaCard.{u}) (f x : K.ExtDomain) :
    K.app K.extRetract (K.app f.1 x.1) = K.app f.1 x.1 := by
  have h1 : K.app f.1 x.1 = K.app K.extRetract (K.app f.1 x.1) := by
    conv_lhs => rw [← f.2, K.app_extRetract_eq]
    rw [K.app_lam (K.isKappaCont_comp (K.isKappaCont_app_right K.extRetract)
      (K.isKappaCont_comp (K.isKappaCont_app_right f.1) (K.isKappaCont_app_right K.extRetract)))]
    rw [x.2]
  exact h1.symm

/-- Application in `ExtDomain K` (literally inherited from `P(κ)`). -/
def appE (K : KappaCard.{u}) (f x : K.ExtDomain) : K.ExtDomain :=
  ⟨K.app f.1 x.1, K.app_mem_extDomain f x⟩

/-- `κ`-continuity for functions on `ExtDomain K`. -/
def IsKappaContE (K : KappaCard.{u}) (Φ : K.ExtDomain → K.ExtDomain) : Prop :=
  K.IsKappaCont (fun x => (Φ (K.toExt x)).1)

/-- Abstraction in `ExtDomain K`. -/
def lamE (K : KappaCard.{u}) (Φ : K.ExtDomain → K.ExtDomain) (hΦ : K.IsKappaContE Φ) :
    K.ExtDomain :=
  ⟨K.lam (fun x => (Φ (K.toExt x)).1), by
    change K.app K.extRetract (K.lam (fun x => (Φ (K.toExt x)).1)) =
      K.lam (fun x => (Φ (K.toExt x)).1)
    rw [K.app_extRetract_eq]
    ext g
    rcases heq : K.code.symm g with ⟨e, b⟩
    have hg : g = K.code (e, b) := K.code.symm_apply_eq.mp heq
    rw [hg, K.mem_lam_code, K.mem_lam_code]
    rw [K.app_lam hΦ]
    have hto : K.toExt (K.app K.extRetract e.1) = K.toExt e.1 :=
      Subtype.ext (K.app_extRetract_idem e.1)
    rw [hto, (Φ (K.toExt e.1)).2]⟩

/-- Exact `β`-reduction in `ExtDomain K`. -/
theorem appE_lamE (K : KappaCard.{u}) {Φ : K.ExtDomain → K.ExtDomain} (hΦ : K.IsKappaContE Φ)
    (x : K.ExtDomain) : K.appE (K.lamE Φ hΦ) x = Φ x := by
  apply Subtype.ext
  change K.app (K.lam (fun y => (Φ (K.toExt y)).1)) x.1 = (Φ x).1
  rw [K.app_lam hΦ]
  have hx : K.toExt x.1 = x := Subtype.ext x.2
  rw [hx]

/-- Full untyped `η`-extensionality in `ExtDomain K`. -/
theorem extE (K : KappaCard.{u}) {f g : K.ExtDomain}
    (h : ∀ x : K.ExtDomain, K.appE f x = K.appE g x) : f = g := by
  apply Subtype.ext
  rw [← f.2, ← g.2, K.app_extRetract_eq f.1, K.app_extRetract_eq g.1]
  congr 1
  funext y
  have hy := congrArg Subtype.val (h (K.toExt y))
  change K.app f.1 (K.app K.extRetract y) = K.app g.1 (K.app K.extRetract y) at hy
  rw [hy]

/-- `η`-rule: `lamE (appE f) = f`. -/
theorem lamE_appE (K : KappaCard.{u}) (f : K.ExtDomain) :
    K.lamE (K.appE f)
      (K.isKappaCont_comp (K.isKappaCont_app_right f.1) (K.isKappaCont_app_right K.extRetract)) =
      f := by
  apply K.extE
  intro x
  exact K.appE_lamE _ x

end Hstar.KappaDomain.KappaCard
