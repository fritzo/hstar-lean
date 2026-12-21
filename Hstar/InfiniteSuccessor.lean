module

public import Hstar.FixedPointUniqueness
public import Hstar.DataConstructors
import Hstar.Head.SpineInversion
import Mathlib.Data.List.Nodup

/-!
# Uniqueness of the infinite Scott successor spine

Each finite readback below every TOP-based prefix already lies below
the least fixed point. Tuple probes expose the payload of a successor
without assuming additivity in that argument.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

private def extendTail {n : Nat} (tail : List (Fin n)) : List (Fin (n + 1)) :=
  tail.map Fin.succ ++ [0]

private theorem extend_nodup {n : Nat} {tail : List (Fin n)} (h : tail.Nodup) :
    (extendTail tail).Nodup := by
  rw [extendTail, List.nodup_append_comm]
  simpa [List.nodup_map_iff (Fin.succ_injective _)] using h

private def Below {n : Nat} (b : Bohm n) (x : Behavior) (tail : List (Fin n)) : Prop :=
  ∀ env, b.denote env ≤ applyList x (tail.map env)

private theorem lam_below {n : Nat} (b : Bohm (n + 1)) (x : Behavior) (tail : List (Fin n)) :
    Below (.lam b) x tail ↔ Below b x (extendTail tail) := by
  constructor
  · intro h env
    have ha := app_mono (h (fun i => env i.succ)) (le_refl (env 0))
    have he : Fin.cases (env 0) (fun i => env i.succ) = env :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [Bohm.denote_lam_apply, he] at ha
    simpa only [extendTail, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, applyList_append, applyList] using ha
  · intro h env
    apply le_of_app_le
    intro z
    rw [Bohm.denote_lam_apply]
    simpa only [extendTail, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, applyList_append, applyList, Fin.cases_zero, Fin.cases_succ] using
      h (Fin.cases z env)

private theorem head_fields {n : Nat} (v i f : Fin n) (bs : BohmArgs n)
    (tail : List (Fin n)) (ht : f ∉ tail) (x : Behavior)
    (h : Below (.head v bs) (inr x) (i :: f :: tail)) :
    v = f ∧ ∃ a as', bs = .cons a as' ∧ Below a x [] ∧
      ∀ env, List.Forall₂ (· ≤ ·) (as'.values env) (tail.map env) := by
  have hv : v = f := by
    by_contra hn
    let env := Function.update (fun _ : Fin n => (⊥ : Behavior)) v TOP
    have he := h env
    have hf : env f = ⊥ := Function.update_of_ne (Ne.symm hn) ..
    rw [Bohm.denote_head_values, show env v = TOP from Function.update_self .., applyList_top,
      List.map_cons, List.map_cons, applyList, applyList, inr_apply, hf, bot_apply, applyList_bot] at he
    simp at he
  subst v
  let wide := max bs.elems.length (tail.length + 1)
  have hfields : ∀ width ≥ wide, ∀ env : Fin n → Behavior, env f = tupleProbe width →
      List.Forall₂ (· ≤ ·) (bs.values env) (x :: tail.map env) := by
    intro width hw env hf
    have hh := h env
    rw [Bohm.denote_head_values, List.map_cons, List.map_cons, applyList, applyList, inr_apply,
      hf] at hh
    apply tupleProbe_spine_le _ _ hh
    · rw [BohmArgs.values_elems, List.length_map]
      exact (le_max_left ..).trans hw
    · rw [List.length_cons, List.length_map]
      exact (le_max_right ..).trans hw
  cases ebs : bs with
  | nil =>
    rw [ebs] at hfields
    cases hfields wide le_rfl (fun _ => tupleProbe wide) rfl
  | cons a as' =>
    rw [ebs] at hfields
    refine ⟨rfl, a, as', rfl, ?_, ?_⟩
    · intro env
      apply bohm_le_of_tupleProbe a f env x wide
      intro width hw
      exact (List.forall₂_cons.mp (hfields width hw _ (Function.update_self ..))).1
    · have hs width hw env hf := (List.forall₂_cons.mp (hfields width hw env hf)).2
      simp only [BohmArgs.values_elems] at hs ⊢
      exact forward_spine_of_tupleProbe _ _ ht wide hs

private theorem spine_bound {n : Nat} (b : Bohm n) (tail : List (Fin n)) (ht : tail.Nodup)
    (d : Nat) (hd : b.weight ≤ d) (h : Below b (unfoldFromTop SUC d) tail) :
    Below b (fixed SUC) tail := by
  have hpos : 0 < d := b.weight_pos.trans_le hd
  cases eb : b with
  | bot => exact fun env => (Bohm.denote_bot env).trans_le _root_.bot_le
  | top =>
    rw [eb] at h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have he := h (fun _ => ⊥)
    rw [Bohm.denote_top] at he
    change TOP ≤ applyList (inr (unfoldFromTop SUC r)) _ at he
    cases tail with
    | nil =>
      have := app_mono (app_mono he (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
      simp [applyList, top_apply, inr_apply, bot_apply] at this
    | cons i t =>
      cases t with
      | nil =>
        have := app_mono he (le_refl (⊥ : Behavior))
        simp [applyList, top_apply, inr_apply, bot_apply] at this
      | cons => simp [applyList, inr_apply, bot_apply, applyList_bot] at he
  | join a c =>
    rw [eb] at hd h
    have ha : Below a (unfoldFromTop SUC d) tail := by
      intro env
      exact le_sup_left.trans ((Bohm.denote_join env a c) ▸ h env)
    have hc : Below c (unfoldFromTop SUC d) tail := by
      intro env
      exact le_sup_right.trans ((Bohm.denote_join env a c) ▸ h env)
    intro env
    rw [Bohm.denote_join]
    simp only [Bohm.weight] at hd
    exact sup_le (spine_bound a tail ht d (by omega) ha env)
      (spine_bound c tail ht d (by omega) hc env)
  | lam a =>
    rw [eb] at hd h
    simp only [Bohm.weight] at hd
    exact (lam_below ..).mpr (spine_bound a _ (extend_nodup ht) d (by omega) ((lam_below ..).mp h))
  | kon a =>
    rw [eb] at hd h
    have hl : Below (.lam (a.rename Fin.succ)) (unfoldFromTop SUC d) tail :=
      fun env => (kon_eq_lam_rename a env).symm.trans_le (h env)
    have hw : (a.rename Fin.succ).weight ≤ d := by
      rw [Bohm.weight_rename]
      simp only [Bohm.weight] at hd
      omega
    have hr := spine_bound _ _ (extend_nodup ht) d hw ((lam_below ..).mp hl)
    exact fun env => (kon_eq_lam_rename a env).trans_le ((lam_below ..).mpr hr env)
  | head v bs =>
    rw [eb] at hd h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    change Below _ (inr (unfoldFromTop SUC r)) _ at h
    have he := h (fun _ => TOP)
    rw [Bohm.denote_head_values, applyList_top] at he
    cases tail with
    | nil =>
      have := app_mono (app_mono he (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
      simp [applyList, top_apply, inr_apply, bot_apply] at this
    | cons i t =>
      cases t with
      | nil =>
        have := app_mono he (le_refl (⊥ : Behavior))
        simp [applyList, top_apply, inr_apply, bot_apply] at this
      | cons f tail =>
        obtain ⟨rfl, a, as', rfl, ha, hs⟩ :=
          head_fields _ _ _ _ _ (List.nodup_cons.mp ht.of_cons).1 _ h
        have hw : a.weight ≤ r := by simp only [Bohm.weight, BohmArgs.weight] at hd; omega
        have hr := spine_bound a [] (by simp) r hw ha
        intro env
        rw [fixed_unfold]
        change _ ≤ applyList (inr (fixed SUC)) _
        rw [Bohm.denote_head_values, BohmArgs.values, List.map_cons, List.map_cons, applyList,
          applyList, applyList, inr_apply]
        exact applyList_mono₂ (app_mono le_rfl (hr env)) (hs env)
termination_by b.weight
decreasing_by all_goals simp_all only [Bohm.weight, BohmArgs.weight, Bohm.weight_rename]; omega

theorem le_infinite_successor (x : Behavior) (h : ∀ d, x ≤ unfoldFromTop SUC d) :
    x ≤ fixed SUC := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  let t : HeadExpr (Fin 0) := .const c
  change t.eval Fin.elim0 ≤ fixed SUC
  apply headExpr_le_of_readbacks
  intro fuel
  let b := normalReadback fuel t
  exact spine_bound b [] (by simp) b.weight le_rfl
    (fun env => (normalReadback_le fuel t env).trans (h _)) Fin.elim0

end Hstar.Observation.Behavior
