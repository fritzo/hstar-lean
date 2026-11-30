module

public import Hstar.Eta.Compare
import Hstar.CallbackReconstruction
import Hstar.Eta.Projections
import Hstar.Semi
import Mathlib.Order.Fin.Basic

/-! Binary operations below J split into their two unary slices. -/

@[expose] public section

namespace Hstar.Observation.Behavior

private theorem unique_lift {n m : Nat} (ρ : Fin n → Fin m) (v : Fin n)
    (hv : ∀ w, ρ w = ρ v → w = v) :
    ∀ w, LambdaKappa.liftRen ρ w = LambdaKappa.liftRen ρ v.succ → w = v.succ := by
  intro w hw
  cases w using Fin.cases with
  | zero => exact False.elim (Fin.succ_ne_zero _ hw.symm)
  | succ w => exact congrArg Fin.succ (hv w (Fin.succ_inj.mp hw))

private theorem unique_slots_lift {n m : Nat} (ρ : Fin n → Fin m) (xs : List (Fin n))
    (hx : ∀ i ∈ xs, ∀ w, ρ w = ρ i → w = i) :
    ∀ i ∈ xs.map Fin.succ ++ [0], ∀ w,
      LambdaKappa.liftRen ρ w = LambdaKappa.liftRen ρ i → w = i := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact unique_lift ρ j (hx j hj)
  · have he : i = 0 := List.mem_singleton.mp hi
    subst i
    intro w hw
    cases w using Fin.cases with
    | zero => rfl
    | succ w => simp [LambdaKappa.liftRen] at hw

private theorem reflect_args {n m : Nat} (fuel : Nat)
    (hrec : ∀ (b : Bohm n) (ρ : Fin n → Fin m) (v : Fin n),
      (∀ w, ρ w = ρ v → w = v) →
      etaCompare fuel (b.rename ρ) (ρ v) [] = true → etaCompare fuel b v [] = true)
    (bs : BohmArgs n) (ρ : Fin n → Fin m) (xs : List (Fin n))
    (hx : ∀ i ∈ xs, ∀ w, ρ w = ρ i → w = i)
    (h : (bs.rename ρ).test (fun b i => etaCompare fuel b i []) (xs.map ρ) = true) :
    bs.test (fun b i => etaCompare fuel b i []) xs = true := by
  cases bs with
  | nil => cases xs <;> exact h
  | cons b bs =>
    cases xs with
    | nil => cases h
    | cons i xs =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr
        ⟨hrec b ρ i (hx i (List.mem_cons_self)) hb,
          reflect_args fuel hrec bs ρ xs (fun j hj => hx j (List.mem_cons_of_mem _ hj)) ht⟩

/-- Identifying unrelated variables cannot hide a failed comparison when
all variables named by the comparison have singleton fibers. -/
theorem etaCompare_rename_reflect (fuel : Nat) {n m : Nat} (b : Bohm n)
    (ρ : Fin n → Fin m) (v : Fin n) (xs : List (Fin n))
    (hv : ∀ w, ρ w = ρ v → w = v)
    (hx : ∀ i ∈ xs, ∀ w, ρ w = ρ i → w = i)
    (h : etaCompare fuel (b.rename ρ) (ρ v) (xs.map ρ) = true) :
    etaCompare fuel b v xs = true := by
  induction fuel generalizing n m b ρ v xs with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => rfl
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ih a ρ v xs hv hx ha, ih b ρ v xs hv hx hb⟩
    | lam b =>
      apply ih b (LambdaKappa.liftRen ρ) v.succ (xs.map Fin.succ ++ [0])
        (unique_lift ρ v hv) (unique_slots_lift ρ xs hx)
      unfold LambdaKappa.liftRen
      simpa only [Bohm.rename, etaCompare, List.map_append, List.map_map,
        List.map_cons, List.map_nil, LambdaKappa.liftRen, Function.comp_def,
        Fin.cases_succ, Fin.cases_zero] using h
    | kon b =>
      apply ih (b.rename Fin.succ) (LambdaKappa.liftRen ρ) v.succ
        (xs.map Fin.succ ++ [0]) (unique_lift ρ v hv) (unique_slots_lift ρ xs hx)
      unfold LambdaKappa.liftRen
      simpa only [Bohm.rename_comp, Bohm.rename, etaCompare, List.map_append, List.map_map,
        List.map_cons, List.map_nil, LambdaKappa.liftRen, Function.comp_def,
        Fin.cases_succ, Fin.cases_zero] using h
    | head w bs =>
      obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
      have he : w = v := hv w (beq_iff_eq.mp hw)
      subst w
      exact Bool.and_eq_true_iff.mpr ⟨by simp,
        reflect_args fuel (fun b ρ v hv h => ih b ρ v [] hv (by simp) h) bs ρ xs hx ht⟩

private theorem renamed_args_eq {n m : Nat} (fuel : Nat) (bs : BohmArgs n)
    (ρ : Fin n → Fin m) (xs : List (Fin n))
    (hx : ∀ i ∈ xs, ∀ w, ρ w = ρ i → w = i)
    (h : (bs.rename ρ).test (fun b i => etaCompare fuel b i []) (xs.map ρ) = true)
    (env env' : Fin n → Behavior) (he : ∀ i ∈ xs, env i = env' i) :
    bs.values env = bs.values env' := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases xs with
    | nil => cases h
    | cons i xs =>
      obtain ⟨hb, ht⟩ := Bool.and_eq_true_iff.mp h
      have hc := etaCompare_rename_reflect fuel b ρ i []
        (hx i (List.mem_cons_self)) (by simp) hb
      obtain ⟨p, hp⟩ := etaCompare_projection fuel b i [] hc
      change b.denote env :: bs.values env = b.denote env' :: bs.values env'
      rw [hp env, hp env', he i (List.mem_cons_self),
        renamed_args_eq fuel bs ρ xs (fun j hj => hx j (List.mem_cons_of_mem _ hj)) ht
          env env' (fun j hj => he j (List.mem_cons_of_mem _ hj))]
      rfl

/-- A comparison after merging head variables is additive in that fiber.
Its argument slots remain fixed and have singleton fibers. -/
theorem etaCompare_merged_split (fuel : Nat) {n m : Nat} (b : Bohm n)
    (ρ : Fin n → Fin m) (v : Fin m) (xs : List (Fin n))
    (hx : ∀ i ∈ xs, ∀ w, ρ w = ρ i → w = i)
    (h : etaCompare fuel (b.rename ρ) v (xs.map ρ) = true)
    (env left right : Fin n → Behavior)
    (hh : ∀ w, ρ w = v → env w = left w ⊔ right w)
    (hs : ∀ i ∈ xs, env i = left i ∧ env i = right i) :
    b.denote env = b.denote left ⊔ b.denote right := by
  induction fuel generalizing n m b ρ v xs with
  | zero => cases h
  | succ fuel ih =>
    cases b with
    | bot => simp only [Bohm.denote_bot, sup_idem]
    | top => cases h
    | join a b =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [Bohm.denote_join, ih a ρ v xs hx ha env left right hh hs,
        ih b ρ v xs hx hb env left right hh hs, Bohm.denote_join, Bohm.denote_join]
      exact sup_sup_sup_comm _ _ _ _
    | lam b =>
      apply ext
      intro z
      rw [Bohm.denote_lam_apply, sup_app, Bohm.denote_lam_apply, Bohm.denote_lam_apply]
      refine ih b (LambdaKappa.liftRen ρ) v.succ (xs.map Fin.succ ++ [0])
        (unique_slots_lift ρ xs hx) ?_ (Fin.cases z env) (Fin.cases z left)
        (Fin.cases z right) ?_ ?_
      · unfold LambdaKappa.liftRen
        simpa only [Bohm.rename, etaCompare, List.map_append, List.map_map,
          List.map_cons, List.map_nil, LambdaKappa.liftRen, Function.comp_def,
          Fin.cases_succ, Fin.cases_zero] using h
      · intro w hw
        cases w using Fin.cases with
        | zero => exact False.elim (Fin.succ_ne_zero _ hw.symm)
        | succ w => exact hh w (Fin.succ_inj.mp hw)
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          exact hs j hj
        · have he : i = 0 := List.mem_singleton.mp hi
          subst i
          exact ⟨rfl, rfl⟩
    | kon b =>
      apply ext
      intro z
      rw [Bohm.denote_kon_apply, sup_app, Bohm.denote_kon_apply, Bohm.denote_kon_apply]
      have hc : etaCompare fuel ((b.rename Fin.succ).rename (LambdaKappa.liftRen ρ))
          v.succ ((xs.map Fin.succ ++ [0]).map (LambdaKappa.liftRen ρ)) = true := by
        rw [Bohm.rename_comp]
        simpa only [Bohm.rename, etaCompare, Bohm.rename_comp, List.map_append, List.map_map,
          List.map_cons, List.map_nil, LambdaKappa.liftRen, Function.comp_def,
          Fin.cases_succ, Fin.cases_zero] using h
      have he := ih (b.rename Fin.succ) (LambdaKappa.liftRen ρ) v.succ
        (xs.map Fin.succ ++ [0]) (unique_slots_lift ρ xs hx) hc
        (Fin.cases z env) (Fin.cases z left) (Fin.cases z right) ?_ ?_
      · simpa only [Bohm.denote_rename, Fin.cases_succ] using he
      · intro w hw
        cases w using Fin.cases with
        | zero => exact False.elim (Fin.succ_ne_zero _ hw.symm)
        | succ w => exact hh w (Fin.succ_inj.mp hw)
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          exact hs j hj
        · have he : i = 0 := List.mem_singleton.mp hi
          subst i
          exact ⟨rfl, rfl⟩
    | head w bs =>
      obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
      have hl := renamed_args_eq fuel bs ρ xs hx ht env left (fun i hi => (hs i hi).1)
      have hr := renamed_args_eq fuel bs ρ xs hx ht env right (fun i hi => (hs i hi).2)
      rw [Bohm.denote_head_values, Bohm.denote_head_values, Bohm.denote_head_values,
        hh w (beq_iff_eq.mp hw), applyList_sup, ← hl, ← hr]

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

theorem selectorDiagonal_apply (f x : Behavior) :
    app (app (Algebra.denote .w) f) x = app (app f x) x := Algebra.w_apply f x

/-- The diagonal bound is equivalent to the binary selector bound. -/
theorem diagonal_le_identity_iff (f : Behavior) :
    app (Algebra.denote .w) f ≤ Algebra.denote .identity ↔ f ≤ Algebra.denote .j := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    apply Algebra.le_of_app_le
    intro y
    change app (app f x) y ≤ app (app (Algebra.denote .j) x) y
    rw [j_apply]
    have hh := app_mono h (le_refl (x ⊔ y))
    rw [selectorDiagonal_apply, identity_apply] at hh
    exact (app_mono (app_mono le_rfl le_sup_left) le_sup_right).trans hh
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app (app (Algebra.denote .w) f) x ≤ app (Algebra.denote .identity) x
    rw [selectorDiagonal_apply, identity_apply]
    have hh := app_mono (app_mono h (le_refl x)) (le_refl x)
    simpa only [j_apply, sup_idem] using hh

private theorem bohm_selector_split (b : Bohm 0) (hb : b.denote Fin.elim0 ≤ Algebra.denote .j)
    (x y : Behavior) :
    app (app (b.denote Fin.elim0) x) y =
      app (app (b.denote Fin.elim0) x) ⊥ ⊔ app (app (b.denote Fin.elim0) ⊥) y := by
  let body := b.etaBody 2
  let ρ : Fin 2 → Fin 1 := fun _ => 0
  let diagonal : Bohm 0 := .lam (body.rename ρ)
  have he : diagonal.denote Fin.elim0 = app (Algebra.denote .w) (b.denote Fin.elim0) := by
    apply ext
    intro z
    rw [Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_etaBody, selectorDiagonal_apply]
    rfl
  have hc : etaCompare body.weight (body.rename ρ) 0 [] = true := by
    have ht := (identityCompare_iff diagonal.weight diagonal le_rfl).mpr
      (he ▸ (diagonal_le_identity_iff _).mpr hb)
    simpa only [diagonal, Bohm.weight, Bohm.weight_rename, identityCompare] using ht
  let env : Fin 2 → Behavior := Fin.cases y (Fin.cases x Fin.elim0)
  let left : Fin 2 → Behavior := Fin.cases ⊥ (Fin.cases x Fin.elim0)
  let right : Fin 2 → Behavior := Fin.cases y (Fin.cases ⊥ Fin.elim0)
  have hs := etaCompare_merged_split body.weight body ρ 0 [] (by simp) hc env left right
    (by
      intro w _
      refine Fin.cases ?_ (fun j => ?_) w
      · exact (bot_sup_eq y).symm
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        exact (sup_bot_eq x).symm) (by simp)
  simpa only [body, Bohm.denote_etaBody, env, left, right, List.ofFn_succ, List.ofFn_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, Fin.cases_zero, Fin.cases_succ,
    List.append_nil, List.cons_append, applyList] using hs

/-- Every binary operation below J is the join of its two unary slices. -/
theorem selector_split {f : Behavior} (hf : f ≤ Algebra.denote .j) (x y : Behavior) :
    app (app f x) y = app (app f x) ⊥ ⊔ app (app f ⊥) y := by
  apply le_antisymm
  · induction x using Quotient.inductionOn with | h x
    induction y using Quotient.inductionOn with | h y
    let c : Context := .appLeft (.appLeft .hole x) y
    apply c.act_le_of_bohm
    intro b hb
    change app (app (b.denote Fin.elim0) (ofCode x)) (ofCode y) ≤ _
    rw [bohm_selector_split b (hb.trans hf)]
    exact sup_le_sup (app_mono (app_mono hb le_rfl) le_rfl)
      (app_mono (app_mono hb le_rfl) le_rfl)
  · exact sup_le (app_mono le_rfl _root_.bot_le)
      (app_mono (app_mono le_rfl _root_.bot_le) le_rfl)

end Hstar.Observation.Behavior
