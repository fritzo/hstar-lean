module

public import Hstar.Hereditary.CodeNegative
public import Hstar.Hereditary.CodeClosure
import Hstar.Hereditary.CodeUniversal
import Hstar.Hereditary.PrenexClosure
import Hstar.CallbackObservations

/-!
# Fixed points and use types at negative payloads

Every code cast is a closure (`codeRaw_isClosure_all`), but at a code with
a negative `any` its fixed points are not described by finite code-typed
terms. At `(a -> any) -> a` a code-typed term cannot use its argument
`h`: a logical relation that ignores values of type `any`
(`CodeTyped.indep`) shows that its denotation does not depend on `h`. The
cast output `fun h => DIV (h TOP)` is fixed, yet every code-typed term below
it is BOT at `h = I` while the output is TOP there
(`negAnyCode_fixed_not_typedCover`).

A value of type `any` is retracted at the type of its use. At
`(a -> any) -> a -> a`, the term `fun h y => h y y` uses `h y` at type
`a -> a`, and its cast is `fun h y => C (h y) y`, where `C` is the cast at
`a -> a` (`codeRaw_mixCode_applyArgTwice`). For the nested use
`fun h y => h (h y y) y` the cast is `fun h y => C (h (C (h y) y)) y`
(`codeRaw_mixCode_nested`). The lower bound uses one exact tagged pair that
attains `C` on every finite source up to a weight bound
(`prenexRaw_bounded_eq_probe`), so it serves both uses at once.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-! ## A relation that ignores payloads -/

/-- Equality at bound atoms, no constraint at `any`, and the logical lift
at arrows. -/
def IndepRel {n : Nat} : Code n → Behavior → Behavior → Prop
  | .atom none, _, _ => True
  | .atom (some _), x, x' => x = x'
  | .arrow a b, f, f' => ∀ x x', IndepRel a x x' → IndepRel b (app f x) (app f' x')

private theorem indepRel_bot {n : Nat} (a : Code n) : IndepRel a ⊥ ⊥ := by
  induction a with
  | atom o => cases o <;> simp [IndepRel]
  | arrow a b _ hb =>
    intro x x' _
    rw [bot_apply, bot_apply]
    exact hb

private theorem indepRel_top {n : Nat} (a : Code n) : IndepRel a TOP TOP := by
  induction a with
  | atom o => cases o <;> simp [IndepRel]
  | arrow a b _ hb =>
    intro x x' _
    rw [top_apply, top_apply]
    exact hb

private theorem indepRel_join {n : Nat} (a : Code n) {x y x' y' : Behavior}
    (hx : IndepRel a x x') (hy : IndepRel a y y') : IndepRel a (x ⊔ y) (x' ⊔ y') := by
  induction a generalizing x y x' y' with
  | atom o =>
    cases o with
    | none => trivial
    | some i =>
      change x = x' at hx
      change y = y' at hy
      change x ⊔ y = x' ⊔ y'
      rw [hx, hy]
  | arrow a b _ hb =>
    intro z z' hz
    rw [sup_app, sup_app]
    exact hb (hx z z' hz) (hy z z' hz)

/-- Code-typed terms respect `IndepRel`: values of type `any` cannot be
used at other types. -/
theorem CodeTyped.indep {n m : Nat} {Γ : Fin m → Code n} {u : LambdaKappa m} {a : Code n}
    (h : CodeTyped Γ u a) : ∀ env env' : Fin m → Behavior,
      (∀ v, IndepRel (Γ v) (env v) (env' v)) → IndepRel a (u.denote env) (u.denote env') := by
  induction h with
  | var Γ v => exact fun _ _ he => he v
  | bot Γ a =>
    intro _ _ _
    change IndepRel a (Algebra.denote .bottom) (Algebra.denote .bottom)
    rw [denote_bottom]
    exact indepRel_bot a
  | top Γ a =>
    intro _ _ _
    change IndepRel a (Algebra.denote .top) (Algebra.denote .top)
    rw [denote_top]
    exact indepRel_top a
  | app _ _ ihf ihx =>
    intro env env' he
    exact ihf env env' he _ _ (ihx env env' he)
  | join _ _ ihx ihy =>
    intro env env' he
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact indepRel_join _ (ihx env env' he) (ihy env env' he)
  | lam _ ih =>
    intro env env' he x x' hx
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    apply ih
    intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · exact hx
    · exact he i
  | kon _ ih =>
    intro env env' he x x' _
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact ih env env' he
  | payload => intro _ _ _; trivial

/-- At `(a -> any) -> a` a closed code-typed term ignores its argument. -/
theorem negAnyCode_typed_const {u : LambdaKappa 0} (hu : CodeTyped Fin.elim0 u negAnyCode)
    (h h' : Behavior) : app (u.denote Fin.elim0) h = app (u.denote Fin.elim0) h' :=
  hu.indep Fin.elim0 Fin.elim0 (fun v => Fin.elim0 v) h h' (fun _ _ _ => trivial)

/-! ## Fixed points are not typed covers -/

/-- At `(a -> any) -> a`, the cast output `fun h => DIV (h TOP)` is a fixed
point of the cast, but it is not covered by finite code-typed terms. So
the description of fixed points by typed covers (`codeRaw_fixed_iff`)
does not extend to negative payloads. -/
theorem negAnyCode_fixed_not_typedCover :
    let F := app (codeRaw negAnyCode) (applyTop.denote Fin.elim0)
    app (codeRaw negAnyCode) F = F ∧ ¬ CodeTypedCover negAnyCode F := by
  intro F
  refine ⟨le_antisymm (codeRaw_idempotent _ _) (codeRaw_extensive _ _), ?_⟩
  intro hcov
  let c : Observation.Context := .appLeft .hole (.ofTerm .identity)
  have hc (x : Behavior) : c.act x = app x (Algebra.denote .identity) := by
    change app x (ofCode (.ofTerm .identity)) = _
    rw [denote_eq]
  have hF (h : Behavior) : app F h = app div (app h TOP) := codeRaw_negAnyCode_applyTop h
  have hn : c.act F ≠ ⊥ := by
    rw [hc, hF, Behavior.identity_apply, div_top]
    exact Behavior.bot_ne_top.symm
  obtain ⟨u, hu, hle, hobs⟩ := hcov c hn
  apply hobs
  rw [hc, negAnyCode_typed_const hu _ ⊥]
  apply le_antisymm ?_ _root_.bot_le
  refine (app_mono hle le_rfl).trans ?_
  rw [hF, bot_apply, div_bot]

/-! ## Use types -/

/-- The cast at `a -> a`. -/
def endoCode : Code 1 := .arrow (Code.var 0) (Code.var 0)

private theorem endo_instance (r s v y : Behavior) :
    app (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) endoCode).1 v) y =
      app r (app v (app s y)) := by
  rw [endoCode, probe_retract_at]
  rfl

private theorem endo_instance_le {r s : Behavior} (hrs : Algebra.Admissible r s) (v y : Behavior) :
    app r (app v (app s y)) ≤ app (app (codeRaw endoCode) v) y := by
  have h := (codeRaw_head_le_iff endoCode v _ [y]).mp le_rfl (fun _ => (r, s)) (fun _ => hrs)
  simp only [applyList] at h
  rwa [endo_instance] at h

private theorem single_assign (ρ : Fin 1 → PairData) : ρ = fun _ => ((ρ 0).1, (ρ 0).2) :=
  funext (fun i => by rw [Subsingleton.elim i 0])

/-- At `(a -> any) -> a -> a` the value `h y` of type `any`, used at type
`a -> a`, is cast at `a -> a`. -/
theorem codeRaw_mixCode_applyArgTwice (h y : Behavior) :
    app (app (app (codeRaw mixCode) (applyArgTwice.denote Fin.elim0)) h) y =
      app (app (codeRaw endoCode) (app h y)) y := by
  apply le_antisymm
  · apply (codeRaw_head_le_iff mixCode _ _ [h, y]).mpr
    intro ρ hρ
    rw [single_assign ρ]
    simp only [applyList]
    rw [mixCode_instance_twice]
    have hrs := (Algebra.admissible_iff _ _).mp (hρ 0) y
    exact (app_mono le_rfl (app_mono (app_mono le_rfl hrs) le_rfl)).trans
      (endo_instance_le (hρ 0) (app h y) y)
  · apply codeRaw_le_of_exact endoCode (app h y) _ [y]
    intro ρ hρ he
    rw [single_assign ρ]
    simp only [applyList]
    rw [endo_instance]
    have hrs : app (ρ 0).1 (app (ρ 0).2 y) = y := by
      have := congrArg (fun f : Behavior => app f y) (he 0)
      simpa only [Observation.Behavior.comp_apply, Behavior.identity_apply] using this
    have hinst := (codeRaw_head_le_iff mixCode (applyArgTwice.denote Fin.elim0) _ [h, y]).mp
      le_rfl (fun _ => ((ρ 0).1, (ρ 0).2)) (fun _ => hρ 0)
    simp only [applyList] at hinst
    rw [mixCode_instance_twice, hrs] at hinst
    exact hinst

/-- `fun h y => h (h y y) y`. -/
def applyNested : LambdaKappa 0 :=
  .lam (.lam (.app (.app (.var 1) (.app (.app (.var 1) (.var 0)) (.var 0))) (.var 0)))

theorem mixCode_instance_nested (r s h y : Behavior) :
    app (app (app (probePair (extendAssign (fun _ : Fin 1 => (r, s))) mixCode).1
      (applyNested.denote Fin.elim0)) h) y =
        app r (app (app h (app r (app (app h (app r (app s y))) (app s y)))) (app s y)) := by
  rw [mixCode, probe_retract_at, probe_retract_at, applyNested, LambdaKappa.denote_lam_apply,
    LambdaKappa.denote_lam_apply]
  change app r (app (app (app (probePair _ (.arrow (Code.var 0) Code.any)).2 h)
    (app (app (app (probePair _ (.arrow (Code.var 0) Code.any)).2 h) (app s y)) (app s y)))
    (app s y)) = _
  rw [probe_section_at, probe_section_at]
  change app r (app (app (Algebra.denote .identity) (app h (app r
    (app (app (Algebra.denote .identity) (app h (app r (app s y)))) (app s y))))) (app s y)) = _
  rw [Behavior.identity_apply, Behavior.identity_apply]

/-- The nested use `fun h y => h (h y y) y` casts below the use-type
reading `fun h y => C (h (C (h y) y)) y`. -/
theorem codeRaw_mixCode_nested_le (h y : Behavior) :
    app (app (app (codeRaw mixCode) (applyNested.denote Fin.elim0)) h) y ≤
      app (app (codeRaw endoCode)
        (app h (app (app (codeRaw endoCode) (app h y)) y))) y := by
  apply (codeRaw_head_le_iff mixCode _ _ [h, y]).mpr
  intro ρ hρ
  rw [single_assign ρ]
  simp only [applyList]
  rw [mixCode_instance_nested]
  have hrs := (Algebra.admissible_iff _ _).mp (hρ 0) y
  have hin : app (ρ 0).1 (app (app h (app (ρ 0).1 (app (ρ 0).2 y))) (app (ρ 0).2 y)) ≤
      app (app (codeRaw endoCode) (app h y)) y :=
    (app_mono le_rfl (app_mono (app_mono le_rfl hrs) le_rfl)).trans
      (endo_instance_le (hρ 0) (app h y) y)
  exact (app_mono le_rfl (app_mono (app_mono le_rfl hin) le_rfl)).trans
    (endo_instance_le (hρ 0) _ y)

/-- The prenex form of `endoCode`. -/
private def endoPrenex : ProbeType (Fin 1) := .arrow (.atom 0) (.atom 0)

/-- One exact pair attains the cast at `a -> a` on every finite source of
weight at most `W`. -/
private theorem endo_bounded {W : Nat} (b : Bohm 0) (hb : b.weight ≤ W) (y : Behavior) :
    app (app (codeRaw endoCode) (b.denote Fin.elim0)) y =
      app (Tagged.boundedAssign endoPrenex W 0).1
        (app (b.denote Fin.elim0) (app (Tagged.boundedAssign endoPrenex W 0).2 y)) := by
  have he : endoCode = mapAtoms some endoPrenex := rfl
  rw [he, codeRaw_ofPrenex, prenexRaw_bounded_eq_probe endoPrenex b hb, endoPrenex,
    probe_retract_at]
  rfl

/-- The nested use `fun h y => h (h y y) y` casts to the use-type reading
`fun h y => C (h (C (h y) y)) y`. Both casts at `a -> a` are attained, on
finite approximations, by one exact tagged pair. -/
theorem codeRaw_mixCode_nested (h y : Behavior) :
    app (app (app (codeRaw mixCode) (applyNested.denote Fin.elim0)) h) y =
      app (app (codeRaw endoCode)
        (app h (app (app (codeRaw endoCode) (app h y)) y))) y := by
  apply le_antisymm (codeRaw_mixCode_nested_le h y)
  apply Observation.Behavior.le_of_context_ne_bot
  intro c hc
  obtain ⟨k, hk⟩ := c.represent
  let C := codeRaw endoCode
  let ev := evalAt y
  let G1 := Algebra.comp k (Algebra.comp ev (Algebra.comp C (Algebra.comp h (Algebra.comp ev C))))
  have hG1 (u : Behavior) : app G1 u = c.act (app (app C (app h (app (app C u) y))) y) := by
    simp only [G1, ev, Observation.Behavior.comp_apply, evalAt_apply, hk]
  obtain ⟨b1, hb1, h1⟩ := exists_bohm_of_app_ne_bot G1 (app h y) (by rwa [hG1])
  rw [hG1] at h1
  let G2 := Algebra.comp k (Algebra.comp ev C)
  have hG2 (v : Behavior) : app G2 v = c.act (app (app C v) y) := by
    simp only [G2, ev, Observation.Behavior.comp_apply, evalAt_apply, hk]
  obtain ⟨b2, hb2, h2⟩ := exists_bohm_of_app_ne_bot G2 _ (by rwa [hG2])
  rw [hG2] at h2
  let W := b1.weight + b2.weight
  let r := (Tagged.boundedAssign endoPrenex W 0).1
  let s := (Tagged.boundedAssign endoPrenex W 0).2
  have hcancel : app r (app s y) = y := Tagged.boundedAssign_cancel endoPrenex W 0 y
  have hinst := transport_le_codeRaw mixCode (ρ := fun _ => (r, s))
    (fun _ => Tagged.boundedAssign_admissible endoPrenex W 0) (applyNested.denote Fin.elim0)
  have hK := app_mono (app_mono hinst (le_refl h)) (le_refl y)
  rw [mixCode_instance_nested, hcancel] at hK
  have hin : app (app C (b1.denote Fin.elim0)) y ≤ app r (app (app h y) (app s y)) := by
    rw [endo_bounded b1 (show b1.weight ≤ W by omega) y]
    exact app_mono le_rfl (app_mono hb1 le_rfl)
  have hout : app (app C (b2.denote Fin.elim0)) y ≤
      app r (app (app h (app r (app (app h y) (app s y)))) (app s y)) := by
    rw [endo_bounded b2 (show b2.weight ≤ W by omega) y]
    exact app_mono le_rfl (app_mono (hb2.trans (app_mono le_rfl hin)) le_rfl)
  intro hz
  apply h2
  exact le_antisymm ((c.act_mono (hout.trans hK)).trans_eq hz) _root_.bot_le

end Hstar.Hereditary
