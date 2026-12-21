module

public import Hstar.Hereditary.PrenexCoverage
public import Hstar.Hereditary.Codes

/-!
# Splitting the atoms of a prenex cast along two jointly injective coordinates

The long form induction follows Hstar.Hereditary.PrenexCoverage. -/

@[expose] public section

namespace Hstar.Hereditary
open Observation (Behavior)
open Observation.Behavior Tagged
local notation "TOP" => (Top.top : Behavior)
variable {n k l : Nat} (p : Fin n → Fin k) (q : Fin n → Fin l)

private def up (a : ProbeType (Fin n)) (x : Behavior) :=
  tagUp (mapAtoms p a) (tagUp (mapAtoms q a) x)

private def down (a : ProbeType (Fin n)) (x : Behavior) :=
  tagDown (mapAtoms q a) (tagDown (mapAtoms p a) x)

private theorem up_arrow (a b : ProbeType (Fin n)) (f x : Behavior) :
    app (up p q (.arrow a b) f) x = up p q b (app f (down p q a x)) := by
  simp only [up, down, mapAtoms, tagUp_arrow]

private theorem down_arrow (a b : ProbeType (Fin n)) (f x : Behavior) :
    app (down p q (.arrow a b) f) x = down p q b (app f (up p q a x)) := by
  simp only [up, down, mapAtoms, tagDown_arrow]

private theorem up_sup (a : ProbeType (Fin n)) (x y : Behavior) :
    up p q a (x ⊔ y) = up p q a x ⊔ up p q a y := by
  simp only [up, tagUp_sup]

private theorem down_cases {m : Nat} (Γ : Fin m → ProbeType (Fin n)) (env : Fin m → Behavior)
    (a : ProbeType (Fin n)) (x : Behavior) :
    (Fin.cases (down p q a x) (fun v => down p q (Γ v) (env v)) : Fin (m + 1) → Behavior) =
      fun v => down p q ((Fin.cases a Γ : Fin (m + 1) → ProbeType (Fin n)) v)
        ((Fin.cases x env : Fin (m + 1) → Behavior) v) := by
  funext v
  exact Fin.cases rfl (fun _ => rfl) v

set_option maxHeartbeats 800000 in
-- The mutual long-form induction checks both tag layers at once.
mutual

private theorem LongForm.split_denote (hs : ∀ i j, p i = p j → q i = q j → i = j)
    {m : Nat} {Γe : Fin m → TypeCode} {e : LambdaKappa m}
    {a : TypeCode} (hl : LongForm Γe e a) (Γ : Fin m → ProbeType (Fin n))
    (hΓ : ∀ v, Γe v = eraseType (Γ v)) (a' : ProbeType (Fin n)) (ha : a = eraseType a')
    (env : Fin m → Behavior) :
    up p q a' (e.denote (fun v => down p q (Γ v) (env v))) = (retagForm Γ a' e).denote env :=
  match hl with
  | .head hh => by
    obtain ⟨i, rfl⟩ := eraseType_eq_atom ha.symm
    obtain ⟨h, c, hr, hc, hd⟩ := hh.split_denote hs Γ hΓ env
    obtain ⟨j, rfl⟩ := eraseType_eq_atom hc
    rw [retagForm_head Γ i _ h j hr, hd]
    change app (proj (p i)) (app (proj (q i)) (inj (q j) (inj (p j) (h.denote env)))) = _
    rw [proj_inj]
    by_cases hji : j = i
    · subst j
      simp only [↓reduceIte, proj_inj_self]
    · rw [ite_eq_right hji]
      refine Eq.trans (b := TOP) ?_ denote_top.symm
      split
      · rename_i hq
        rw [proj_inj, ite_eq_right (fun hp => hji (hs j i hp hq))]
      · exact proj_top _
  | .bot _ _ => by
    rw [retagForm]
    change up p q a' (Algebra.denote .bottom) = Algebra.denote .bottom
    rw [denote_bottom]
    simp only [up, tagUp_bot]
  | .top _ _ => by
    rw [retagForm]
    change up p q a' (Algebra.denote .top) = Algebra.denote .top
    rw [denote_top]
    simp only [up, tagUp_top]
  | .join hx hy => by
    rw [retagForm, LambdaKappa.denote_join, LambdaKappa.denote_join, up_sup,
      hx.split_denote hs Γ hΓ a' ha env, hy.split_denote hs Γ hΓ a' ha env]
  | @LongForm.lam _ _ body u v hb => by
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow ha.symm
    rw [retagForm]
    apply ext
    intro x
    rw [up_arrow, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply, down_cases p q Γ env u' x]
    exact hb.split_denote hs (Fin.cases u' Γ)
      (fun w => Fin.cases hu.symm (fun w => hΓ w) w) v' hv.symm (Fin.cases x env)
  | @LongForm.kon _ _ body u v hb => by
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow ha.symm
    rw [retagForm]
    apply ext
    intro x
    rw [up_arrow, LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact hb.split_denote hs Γ hΓ v' hv.symm env

private theorem LongHead.split_denote (hs : ∀ i j, p i = p j → q i = q j → i = j)
    {m : Nat} {Γe : Fin m → TypeCode} {e : LambdaKappa m}
    {c : TypeCode} (hl : LongHead Γe e c) (Γ : Fin m → ProbeType (Fin n))
    (hΓ : ∀ v, Γe v = eraseType (Γ v)) (env : Fin m → Behavior) :
    ∃ h c', retagHead Γ e = some (h, c') ∧ eraseType c' = c ∧
      e.denote (fun v => down p q (Γ v) (env v)) = down p q c' (h.denote env) :=
  match hl with
  | .var _ v => ⟨.var v, Γ v, by rw [retagHead], (hΓ v).symm, rfl⟩
  | @LongHead.app _ _ f x u v hf hx => by
    obtain ⟨h, c', hr, hc, hd⟩ := hf.split_denote hs Γ hΓ env
    obtain ⟨u', v', rfl, hu, hv⟩ := eraseType_eq_arrow hc
    refine ⟨.app h (retagForm Γ u' x), v', by rw [retagHead, hr], hv, ?_⟩
    change app (f.denote _) (x.denote _) = down p q v' (app (h.denote env) ((retagForm Γ u' x).denote env))
    rw [hd, down_arrow, hx.split_denote hs Γ hΓ u' hu.symm env]

end


private theorem erase_map (t : ProbeType (Fin n)) :
    eraseType (mapAtoms q t) = eraseType t := by
  induction t with
  | atom => rfl
  | arrow a b ha hb => simp only [mapAtoms, eraseType, ha, hb]

theorem prenexRaw_coarsen (t : ProbeType (Fin n)) :
    prenexRaw (mapAtoms p t) ≤ prenexRaw t := by
  apply le_of_app_le
  intro x
  apply (prenexRaw_head_le_iff _ _ _ []).mpr
  intro ρ hρ
  rw [probePair_mapAtoms]
  exact (prenexRaw_head_le_iff t x _ []).mp le_rfl (fun i => ρ (p i)) (fun i => hρ (p i))

private theorem tag_le (t : ProbeType (Fin n)) (x : Behavior) :
    tagUp t x ≤ app (prenexRaw t) x :=
  (prenexRaw_head_le_iff t x _ []).mp le_rfl tagPair
    (fun i => (Algebra.admissible_iff _ _).mpr (fun y => (proj_inj_self i y).le))

variable (sep : ∀ i j, p i = p j → q i = q j → i = j)
include sep

/-- A single full cast followed by a Scott tag action suffices. -/
theorem prenexRaw_split_tag (t : ProbeType (Fin n)) (x : Behavior) :
    app (prenexRaw t) x = tagUp (mapAtoms p t) (app (prenexRaw (mapAtoms q t)) x) := by
  apply le_antisymm
  · obtain ⟨u, hu⟩ := ofCode_surjective (prenexRaw t)
    rw [← hu]
    apply (Observation.Context.appRight u .hole).act_le_of_bohm (f := x)
    intro b hb
    change app (ofCode u) (b.denote Fin.elim0) ≤ _
    rw [hu]
    refine le_trans ?_ (app_mono (le_refl (probePair tagPair (mapAtoms p t)).1)
      (app_mono (le_refl (prenexRaw (mapAtoms q t))) hb))
    change _ ≤ tagUp (mapAtoms p t) (app (prenexRaw (mapAtoms q t)) (b.denote Fin.elim0))
    rw [prenexRaw_finite_eq_repair, prenexRaw_finite_eq_tagUp, erase_map, raw_finite_eq_repair]
    have h := (repair_longForm (eraseType t) b).split_denote p q sep
      (Fin.elim0 : Fin 0 → ProbeType (Fin n)) (fun v => Fin.elim0 v) t rfl Fin.elim0
    have he : (fun v : Fin 0 => down p q ((Fin.elim0 : Fin 0 → ProbeType (Fin n)) v)
        (Fin.elim0 v)) = Fin.elim0 := funext (fun v => Fin.elim0 v)
    rw [he] at h
    exact h.ge
  · exact (tag_le _ _).trans ((app_mono (prenexRaw_coarsen p t)
      (app_mono (prenexRaw_coarsen q t) le_rfl)).trans_eq ((prenexRaw_isClosure t).idempotent x))

/-- The two coarser prenex casts compose to the original one. -/
theorem prenexRaw_split (t : ProbeType (Fin n)) :
    Algebra.comp (prenexRaw (mapAtoms p t)) (prenexRaw (mapAtoms q t)) = prenexRaw t := by
  apply ext
  intro x
  rw [Behavior.comp_apply]
  apply le_antisymm
  · exact (app_mono (prenexRaw_coarsen p t) (app_mono (prenexRaw_coarsen q t) le_rfl)).trans_eq
      ((prenexRaw_isClosure t).idempotent x)
  · rw [prenexRaw_split_tag p q sep t x]
    exact tag_le _ _

theorem prenexRaw_split_fixed (t : ProbeType (Fin n)) (x : Behavior) :
    app (prenexRaw t) x = x ↔
      app (prenexRaw (mapAtoms p t)) x = x ∧ app (prenexRaw (mapAtoms q t)) x = x := by
  constructor
  · intro h
    exact ⟨((app_mono (prenexRaw_coarsen p t) le_rfl).trans_eq h).antisymm
        (prenexRaw_extensive _ _),
      ((app_mono (prenexRaw_coarsen q t) le_rfl).trans_eq h).antisymm
        (prenexRaw_extensive _ _)⟩
  · rintro ⟨hp, hq⟩
    rw [← prenexRaw_split p q sep t, Behavior.comp_apply, hq, hp]

end Hstar.Hereditary
