module

public import Hstar.LeastFixedPoint
import Hstar.Head.SpineInversion
import Hstar.Head.Specialization
import Hstar.RuntimeShapeSource
public import Hstar.TupleProbe
public import Hstar.Bohm.Rename
import Mathlib.Data.List.Forall2

/-!
# Uniqueness of a uniform fixed-point selector in concrete H*

A uniform selector is below every finite unfolding from TOP.
Wide Church tuple arguments make these upper bounds reveal the
recursive argument and the forwarded arguments of a finite readback.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)

def unfoldFromTop (f : Behavior) : Nat → Behavior
  | 0 => TOP
  | n + 1 => app f (unfoldFromTop f n)

/-- A tuple bound uniform in all sufficiently large widths holds for
an arbitrary value of the probed variable. -/
theorem bohm_le_of_tupleProbe {n : Nat} (b : Bohm n) (f : Fin n)
    (env : Fin n → Behavior) (z : Behavior) (cutoff : Nat)
    (h : ∀ width ≥ cutoff, b.denote (Function.update env f (tupleProbe width)) ≤ z) :
    b.denote env ≤ z := by
  classical
  let σ (i : Fin n) : HeadExpr Unit :=
    if i = f then .var () else .const (Quotient.out (env i))
  let t := b.toLambda.toHeadExpr.subst σ
  have he (z : Behavior) : t.eval (fun _ => z) = b.denote (Function.update env f z) := by
    rw [HeadExpr.eval_subst, LambdaKappa.eval_toHeadExpr]
    change b.denote (fun i => (σ i).eval (fun _ => z)) = _
    congr 1
    funext i
    by_cases hi : i = f
    · subst i
      simp [σ, HeadExpr.eval]
    · simp only [σ, hi, ↓reduceIte, HeadExpr.eval, Function.update_of_ne hi]
      exact Quotient.out_eq (env i)
  have ht : t.eval (fun _ => TOP) ≤ z := by
    apply t.eval_top_le_of_tupleProbe _ cutoff
    intro width hw
    rw [he]
    exact h width hw
  rw [he] at ht
  refine (b.toLambda.denote_mono_env ?_).trans ht
  intro i
  by_cases hi : i = f
  · subst i
    rw [Function.update_self]
    exact _root_.le_top
  · rw [Function.update_of_ne hi]

private theorem forward_le_of_tupleProbe {n : Nat} (b : Bohm n) {f x : Fin n}
    (hxf : x ≠ f) (cutoff : Nat)
    (h : ∀ width ≥ cutoff, ∀ env : Fin n → Behavior, env f = tupleProbe width → b.denote env ≤ env x)
    (env : Fin n → Behavior) : b.denote env ≤ env x := by
  apply bohm_le_of_tupleProbe b f env _ cutoff
  intro width hw
  simpa only [Function.update_of_ne hxf] using
    h width hw (Function.update env f (tupleProbe width)) (Function.update_self ..)

theorem forward_spine_of_tupleProbe {n : Nat} {f : Fin n}
    (args : List (Bohm n)) (tail : List (Fin n)) (htail : f ∉ tail) (cutoff : Nat)
    (h : ∀ width ≥ cutoff, ∀ env : Fin n → Behavior, env f = tupleProbe width →
      List.Forall₂ (· ≤ ·) (args.map (Bohm.denote env)) (tail.map env))
    (env : Fin n → Behavior) :
    List.Forall₂ (· ≤ ·) (args.map (Bohm.denote env)) (tail.map env) := by
  have hh := (h cutoff le_rfl (fun _ => tupleProbe cutoff) rfl).length_eq
  simp only [List.length_map] at hh
  have hlen : (args.map (Bohm.denote env)).length = (tail.map env).length := by
    simpa only [List.length_map] using hh
  apply List.forall₂_of_length_eq_of_get hlen
  intro i hi hj
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_map]
  have hm : tail[i]'(by simpa only [List.length_map] using hj) ≠ f := by
    intro he
    exact htail (he ▸ List.getElem_mem _)
  apply forward_le_of_tupleProbe _ hm cutoff _ env
  intro width hw ρ hρ
  have hi' : i < (args.map (Bohm.denote ρ)).length := by simpa only [List.length_map] using hi
  have hj' : i < (tail.map ρ).length := by simpa only [List.length_map] using hj
  simpa only [List.get_eq_getElem, List.getElem_map] using (h width hw ρ hρ).get hi' hj'

private def binderTail {n : Nat} (tail : List (Fin n)) : List (Fin (n + 1)) :=
  tail.map Fin.succ ++ [0]

private theorem binderTail_excludes {n : Nat} {f : Fin n} {tail : List (Fin n)}
    (h : f ∉ tail) : f.succ ∉ binderTail tail := by
  simpa [binderTail] using h

private theorem lam_tail_bound {n : Nat} (body : Bohm (n + 1)) (f : Fin n) (tail : List (Fin n))
    (bound : Behavior → Behavior) (P : Behavior → Prop) :
    (∀ env : Fin n → Behavior, P (env f) →
      (Bohm.lam body).denote env ≤ applyList (bound (env f)) (tail.map env)) ↔
    (∀ env : Fin (n + 1) → Behavior, P (env f.succ) →
      body.denote env ≤ applyList (bound (env f.succ)) ((binderTail tail).map env)) := by
  constructor
  · intro h env hf
    have ha := app_mono (h (fun i => env i.succ) hf) (le_refl (env 0))
    have he : Fin.cases (env 0) (fun i => env i.succ) = env :=
      funext (Fin.cases rfl (fun _ => rfl))
    rw [Bohm.denote_lam_apply, he] at ha
    simpa only [binderTail, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, applyList_append, applyList] using ha
  · intro h env hf
    apply le_of_app_le
    intro z
    rw [Bohm.denote_lam_apply]
    have hz := h (Fin.cases z env) (by simpa only [Fin.cases_succ] using hf)
    simpa only [binderTail, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil, applyList_append, applyList, Fin.cases_zero, Fin.cases_succ] using
        hz

theorem kon_eq_lam_rename {n : Nat} (body : Bohm n) (env : Fin n → Behavior) :
    (Bohm.kon body).denote env = (Bohm.lam (body.rename Fin.succ)).denote env := by
  apply ext
  intro z
  rw [Bohm.denote_kon_apply, Bohm.denote_lam_apply, Bohm.denote_rename]
  rfl

private theorem unfoldFromTop_tuple_ne_top (width depth : Nat) (stack : List Behavior)
    (hd : 0 < depth) (hs : stack.length < width) :
    applyList (unfoldFromTop (tupleProbe width) depth) stack ≠ TOP := by
  cases depth with
  | zero => omega
  | succ d =>
    exact tupleProbe_ne_top width (unfoldFromTop (tupleProbe width) d :: stack) (by
      simp only [List.length_cons]
      omega)

/-- Recover finite syntax below a sufficiently deep top-based unfolding.
The pending variables are the arguments already supplied to the upper bound. -/
private theorem bohm_le_fixed_of_tupleProbe {n : Nat} (b : Bohm n) (f : Fin n)
    (tail : List (Fin n)) (htail : f ∉ tail) (depth cutoff : Nat) (hd : b.weight ≤ depth)
    (h : ∀ width ≥ cutoff, ∀ env : Fin n → Behavior, env f = tupleProbe width →
      b.denote env ≤ applyList (unfoldFromTop (tupleProbe width) depth) (tail.map env)) :
    ∀ env : Fin n → Behavior, b.denote env ≤ applyList (fixed (env f)) (tail.map env) := by
  have hpos : 0 < depth := b.weight_pos.trans_le hd
  cases eb : b with
  | bot => exact fun env => (Bohm.denote_bot env).trans_le _root_.bot_le
  | top =>
    rw [eb] at h
    let width := max cutoff (tail.length + 1)
    let env : Fin n → Behavior := fun _ => tupleProbe width
    have ht := h width (le_max_left ..) env rfl
    rw [Bohm.denote_top] at ht
    exact (unfoldFromTop_tuple_ne_top width depth _ hpos
      (by simp only [List.length_map, width]; omega) (top_le_iff.mp ht)).elim
  | join a b =>
    rw [eb] at hd h
    have ha : ∀ width ≥ cutoff, ∀ env : Fin n → Behavior, env f = tupleProbe width →
        a.denote env ≤ applyList (unfoldFromTop (tupleProbe width) depth) (tail.map env) := by
      intro width hw env hf
      exact le_sup_left.trans ((Bohm.denote_join env a b) ▸ h width hw env hf)
    have hb : ∀ width ≥ cutoff, ∀ env : Fin n → Behavior, env f = tupleProbe width →
        b.denote env ≤ applyList (unfoldFromTop (tupleProbe width) depth) (tail.map env) := by
      intro width hw env hf
      exact le_sup_right.trans ((Bohm.denote_join env a b) ▸ h width hw env hf)
    have hda : a.weight ≤ depth := by simp only [Bohm.weight] at hd; omega
    have hdb : b.weight ≤ depth := by simp only [Bohm.weight] at hd; omega
    intro env
    rw [Bohm.denote_join]
    exact sup_le (bohm_le_fixed_of_tupleProbe a f tail htail depth cutoff hda ha env)
      (bohm_le_fixed_of_tupleProbe b f tail htail depth cutoff hdb hb env)
  | lam b =>
    rw [eb] at hd h
    have hdb : b.weight ≤ depth := by simp only [Bohm.weight] at hd; omega
    have hb width hw := (lam_tail_bound b f tail (fun _ => unfoldFromTop (tupleProbe width) depth)
      (· = tupleProbe width)).mp (h width hw)
    have hr := bohm_le_fixed_of_tupleProbe b f.succ (binderTail tail) (binderTail_excludes htail)
      depth cutoff hdb hb
    intro env
    exact (lam_tail_bound b f tail fixed (fun _ => True)).mpr (fun env _ => hr env) env trivial
  | kon b =>
    rw [eb] at hd h
    have hdb : (b.rename Fin.succ).weight ≤ depth := by
      rw [Bohm.weight_rename]
      simp only [Bohm.weight] at hd
      omega
    have hb width hw := (lam_tail_bound (b.rename Fin.succ) f tail
      (fun _ => unfoldFromTop (tupleProbe width) depth) (· = tupleProbe width)).mp
        (fun env hf => (kon_eq_lam_rename b env).symm.trans_le (h width hw env hf))
    have hr := bohm_le_fixed_of_tupleProbe (b.rename Fin.succ) f.succ (binderTail tail)
      (binderTail_excludes htail) depth cutoff hdb hb
    intro env
    rw [kon_eq_lam_rename]
    exact (lam_tail_bound (b.rename Fin.succ) f tail fixed (fun _ => True)).mpr
      (fun env _ => hr env) env trivial
  | head v bs =>
    rw [eb] at hd h
    by_cases hv : v = f
    · subst v
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0)
      let wide := max cutoff (max bs.elems.length (tail.length + 1))
      have hfields : ∀ width ≥ wide, ∀ env : Fin n → Behavior, env f = tupleProbe width →
          List.Forall₂ (· ≤ ·) (bs.values env) (unfoldFromTop (tupleProbe width) d :: tail.map env) := by
        intro width hw env hf
        have hh := h width (le_trans (le_max_left ..) hw) env hf
        rw [Bohm.denote_head_values, hf] at hh
        apply tupleProbe_spine_le _ _ hh
        · rw [BohmArgs.values_elems, List.length_map]
          dsimp [wide] at hw
          omega
        · simp only [List.length_cons, List.length_map]
          dsimp [wide] at hw
          omega
      cases ebs : bs with
      | nil =>
        rw [ebs] at hfields
        cases hfields wide le_rfl (fun _ => tupleProbe wide) rfl
      | cons a bs =>
        rw [ebs] at hd hfields
        have ha width hw env hf := (List.forall₂_cons.mp (hfields width hw env hf)).1
        have hs width hw env hf := (List.forall₂_cons.mp (hfields width hw env hf)).2
        have hda : a.weight ≤ d := by simp only [Bohm.weight, BohmArgs.weight] at hd; omega
        have hp := bohm_le_fixed_of_tupleProbe a f [] (by simp) d wide hda ha
        have hr := forward_spine_of_tupleProbe bs.elems tail htail wide (by
          simpa only [BohmArgs.values_elems] using hs)
        intro env
        rw [Bohm.denote_head_values, BohmArgs.values, applyList]
        apply applyList_mono₂
        · exact (app_mono le_rfl (hp env)).trans_eq (fixed_unfold _).symm
        · rw [BohmArgs.values_elems]
          exact hr env
    · let width := max cutoff (tail.length + 1)
      let env := Function.update (fun _ : Fin n => tupleProbe width) v TOP
      have hf : env f = tupleProbe width := Function.update_of_ne (Ne.symm hv) ..
      have ht := h width (le_max_left ..) env hf
      rw [Bohm.denote_head_values, show env v = TOP from Function.update_self .., applyList_top] at ht
      exact (unfoldFromTop_tuple_ne_top width depth _ hpos
        (by simp only [List.length_map, width]; omega) (top_le_iff.mp ht)).elim
termination_by b.weight
decreasing_by all_goals simp_all only [Bohm.weight, BohmArgs.weight, Bohm.weight_rename]; omega

/-- A uniform bound by all finite unfoldings already implies the least bound. -/
theorem le_leastFixedPoint_of_unfoldFromTop (y : Behavior)
    (hupper : ∀ depth f, app y f ≤ unfoldFromTop f depth) : y ≤ Y := by
  apply Algebra.le_of_app_le
  intro f
  change app y f ≤ app Y f
  rw [leastFixedPoint_apply]
  obtain ⟨c, rfl⟩ := Quotient.exists_rep y
  let t : HeadExpr (Fin 1) := .app (.const c) (.var 0)
  change t.eval (fun _ => f) ≤ fixed f
  apply headExpr_le_of_readbacks
  intro fuel
  let b := normalReadback fuel t
  exact bohm_le_fixed_of_tupleProbe b 0 [] (by simp) b.weight 0 le_rfl (by
    intro width _ env he
    have hh := normalReadback_le fuel t env
    change b.denote env ≤ app (ofCode c) (env 0) at hh
    rw [he] at hh
    exact hh.trans (hupper b.weight _)) (fun _ => f)

theorem eq_leastFixedPoint_of_eq_subs_identity (y : Behavior) (hy : y = app (app S I) y) :
    y = Y := by
  have hfixed (f : Behavior) : app y f = app f (app y f) := by
    have hs : app (app (app S I) y) f = app (app I f) (app y f) := Algebra.s_apply I y f
    simpa only [hs, identity_apply] using congrArg (app · f) hy
  have hupper (depth : Nat) (f : Behavior) : app y f ≤ unfoldFromTop f depth := by
    induction depth with
    | zero => exact _root_.le_top
    | succ d ih => exact (hfixed f).trans_le (app_mono le_rfl ih)
  refine le_antisymm (le_leastFixedPoint_of_unfoldFromTop y hupper) ?_
  apply Algebra.le_of_app_le
  intro f
  change app Y f ≤ app y f
  rw [leastFixedPoint_apply]
  exact fixed_le (hfixed f).ge

end Hstar.Observation.Behavior
