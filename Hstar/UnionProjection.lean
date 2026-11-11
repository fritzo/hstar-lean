module

public import Hstar.Solvability
import Hstar.HeadSpineInversion
import Hstar.HeadSpecialization
import Hstar.JoinedHeadSpine
import Hstar.BohmStrictness
import Mathlib.Data.List.Forall2
public import Hstar.UnionHead
import Hstar.UnionDemand

/-! Pointwise bounded probes of a section suffice for strict payload
descent. The retraction can use different probes of the same union;
its admissibility still projects to one payload at the original stack. -/

@[expose] public section

namespace Hstar.Observation

open Behavior

private theorem head_spine_inversion_of_injection {α : Type} (m : Nat)
    (ρ : Fin (m + 1) → α) (hinj : Function.Injective ρ) (v : α) (args : List (HeadExpr α))
    (h : ∀ env : α → Behavior,
      applyList (env v) (args.map (HeadExpr.eval env)) ≤
        applyList (env (ρ (Fin.last m))) ((etaPending m).map (env ∘ ρ))) :
    v = ρ (Fin.last m) ∧ ∀ env : α → Behavior,
      List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) ((etaPending m).map (env ∘ ρ)) := by
  classical
  have hv : v = ρ (Fin.last m) := by
    by_contra hn
    have he := h (fun x => if x = v then ⊤ else ⊥)
    simp only [ite_true, Ne.symm hn, ite_false, applyList_bot, applyList_top] at he
    exact not_le_of_gt bot_lt_top he
  let σ : α → HeadExpr (Fin (m + 1)) := fun a =>
    if h : ∃ i, ρ i = a then .var (Classical.choose h) else .const .top
  have hσ (i : Fin (m + 1)) : σ (ρ i) = .var i := by
    have he : ∃ j, ρ j = ρ i := ⟨i, rfl⟩
    simp only [σ, he, dite_true]
    exact congrArg HeadExpr.var (hinj (Classical.choose_spec he))
  have hi := head_spine_inversion m (Fin.last m) (args.map (HeadExpr.subst σ)) (fun env => by
    have hh := h (fun a => (σ a).eval env)
    simpa only [hv, hσ, HeadExpr.eval, Function.comp_def, List.map_map, HeadExpr.eval_subst] using hh)
  refine ⟨hv, fun env => ?_⟩
  have hd (a : α) : env a ≤ (σ a).eval (env ∘ ρ) := by
    by_cases ha : ∃ i, ρ i = a
    · simp only [σ, ha, dite_true, HeadExpr.eval, Function.comp_def, Classical.choose_spec ha, le_rfl]
    · simp only [σ, ha, dite_false, HeadExpr.eval]
      exact _root_.le_top
  have transport (ts : List (HeadExpr α)) (ys : List Behavior) :
      List.Forall₂ (· ≤ ·) ((ts.map (HeadExpr.subst σ)).map (HeadExpr.eval (env ∘ ρ))) ys →
        List.Forall₂ (· ≤ ·) (ts.map (HeadExpr.eval env)) ys := by
    induction ts generalizing ys with
    | nil => intro hs; cases hs; exact .nil
    | cons t ts ih =>
      intro hs
      cases hs with
      | cons ht hs =>
        rw [HeadExpr.eval_subst] at ht
        exact .cons ((t.eval_mono_env hd).trans ht) (ih _ hs)
  exact transport args _ (hi.2 (env ∘ ρ))

private theorem outOfUnion_args {α : Type} (fuel : Nat) (env : α → UnionCode)
    (project : ∀ (t : HeadExpr α) (v : α) (c : Code),
      (∀ e : α → Behavior, t.eval e ≤ e v) → OutOfUnion fuel (env v) c →
        OutOfUnion fuel (t.instantiateUnion env) c)
    {args : List (HeadExpr α)} {vars : List α} {ys : List Code}
    (hbound : ∀ e : α → Behavior,
      List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval e)) (vars.map e))
    (hys : List.Forall₂ (OutOfUnion fuel) (vars.map env) ys) :
    List.Forall₂ (OutOfUnion fuel) (args.map (HeadExpr.instantiateUnion env)) ys := by
  induction args generalizing vars ys with
  | nil =>
    cases vars with
    | nil => cases hys; exact .nil
    | cons v vs => have h := hbound (fun _ => ⊤); cases h
  | cons t ts ih =>
    cases vars with
    | nil => have h := hbound (fun _ => ⊤); cases h
    | cons v vs =>
      cases hys with
      | cons hcode hcodes =>
        apply List.Forall₂.cons ?_ (ih (fun e => ?_) hcodes)
        · exact project t v _ (fun e => by cases hbound e with | cons h _ => exact h) hcode
        · cases hbound e with | cons _ h => exact h

private theorem HeadExpr.instantiateUnion_rename {α β : Type} (t : HeadExpr α)
    (ρ : α → β) (env : β → UnionCode) :
    (t.rename ρ).instantiateUnion env = t.instantiateUnion (env ∘ ρ) := by
  induction t with
  | var | const => rfl
  | app f x hf hx => exact congrArg₂ UnionCode.app hf hx

private theorem outOfUnion_projection_aux (fuel : Nat) :
    ∀ {α : Type} (t : HeadExpr α) (v : α) (env : α → UnionCode) (c : Code),
      (∀ e : α → Behavior, t.eval e ≤ e v) → OutOfUnion fuel (env v) c →
        OutOfUnion fuel (t.instantiateUnion env) c := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro α t v env c hb hc
    classical
    by_cases hvar : ∃ w, t = .var w
    · obtain ⟨w, rfl⟩ := hvar
      have hw : w = v := by
        by_contra hn
        have hh := hb (fun a => if a = w then (⊤ : Behavior) else ⊥)
        simp only [HeadExpr.eval, ite_true, Ne.symm hn, ite_false] at hh
        exact not_le_of_gt bot_lt_top hh
      subst w
      exact hc
    apply HeadDemand.of_observe
    intro n hn xs ys hargs hw
    let m := xs.length
    obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) xs rfl
    let ρ : Fin (m + 1) → Fin m ⊕ α := Fin.lastCases (.inr v) Sum.inl
    have hinj : Function.Injective ρ := by
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a
      · refine Fin.lastCases (fun _ => rfl) (fun j h => ?_) b
        simp only [ρ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        cases h
      · refine Fin.lastCases (fun h => ?_) (fun j h => ?_) b
        · simp only [ρ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
          cases h
        · simp only [ρ, Fin.lastCases_castSucc] at h
          exact congrArg Fin.castSucc (Sum.inl.inj h)
    let codeEnv : Fin m ⊕ α → UnionCode := Sum.elim inputs env
    let probes := (etaPending m).map (fun i => HeadExpr.var (ρ i))
    have hstack : (etaPending m).map (codeEnv ∘ ρ) = xs := by
      rw [← hinputs]
      simp only [etaPending, List.map_reverse, List.map_ofFn, Function.comp_def, codeEnv,
        ρ, Fin.lastCases_castSucc, Sum.elim_inl]
    have hw' : WithinUnion n ((t.rename Sum.inr).instantiateUnion codeEnv)
        (probes.map (HeadExpr.instantiateUnion codeEnv)) := by
      rw [HeadExpr.instantiateUnion_rename]
      have hp : probes.map (HeadExpr.instantiateUnion codeEnv) = xs := by
        simpa only [probes, List.map_map, Function.comp_def, HeadExpr.instantiateUnion] using hstack
      rw [hp]
      exact hw
    obtain ⟨result, cost, he, hrun, hle, halt⟩ :=
      HeadExposure.replay_union codeEnv n (t.rename Sum.inr) probes hw'
    have hsem (e : Fin m ⊕ α → Behavior) : result.eval e ≤
        applyList (e (ρ (Fin.last m))) ((etaPending m).map (e ∘ ρ)) := by
      have he' := applyList_mono (hb (fun a => e (.inr a))) ((etaPending m).map (e ∘ ρ))
      exact (he.sound e).trans (by
        simpa only [HeadExpr.evalStack, HeadExpr.eval_rename, probes, List.map_map,
          Function.comp_def, HeadExpr.eval, ρ, Fin.lastCases_last] using he')
    cases result with
    | top =>
      have hz := hsem (fun _ => ⊥)
      rw [applyList_bot] at hz
      exact False.elim (not_le_of_gt bot_lt_top hz)
    | var w args =>
      obtain ⟨rfl, hshape⟩ := head_spine_inversion_of_injection m ρ hinj w args hsem
      have hlt : cost < n := by
        rcases halt with hlt | htop | ⟨a, he⟩
        · exact hlt
        · cases htop
        · exact (hvar (HeadExpr.rename_var_inv _ _ _ he)).elim
      have hs : List.Forall₂ (OutOfUnion (cost - 1)) (((etaPending m).map ρ).map codeEnv) ys := by
        rw [List.map_map, hstack]
        exact hargs.imp (fun _ _ h => HeadDemand.antitone h (Nat.sub_le_sub_right hle 1))
      have hfields := outOfUnion_args (cost - 1) codeEnv
        (fun u a d hu hd => ih _ (by omega) u a codeEnv d hu hd)
        (fun e => by simpa only [List.map_map] using hshape e) hs
      simp only [HeadResult.unionHead, HeadResult.unionStack, codeEnv, ρ,
        Fin.lastCases_last, Sum.elim_inr] at hrun
      obtain ⟨k, hk, hr⟩ := OutOfUnion.observe' (HeadDemand.antitone hc (Nat.le_trans hle hn)) hfields hrun
      exact ⟨k, Nat.le_trans hk hle, hr⟩

private theorem section_union_projection_cost (r sec : Code)
    (hadm : Algebra.Admissible (ofCode r) (ofCode sec))
    {payloads : Set Code} {fuel : Nat} {args : List Code}
    (run : WithinUnion fuel (.code r)
      (.app (.code sec) (.choice payloads) :: args.map UnionCode.code)) :
    ∃ p ∈ payloads, ∃ cost, cost < fuel ∧ Within cost p args := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let env : Fin (m + 1) → UnionCode :=
    Fin.snoc (fun i => UnionCode.code (inputs i)) (UnionCode.choice payloads)
  let t : HeadExpr (Fin (m + 1)) := .const r
  let probes := (.app (.const sec) (.var (Fin.last m))) :: (etaPending m).map HeadExpr.var
  have hstack : (etaPending m).map env = args.map UnionCode.code := by
    rw [Behavior.etaPending_values, ← hinputs]
    simp only [List.map_reverse, List.map_ofFn, Function.comp_def]
  have he : probes.map (HeadExpr.instantiateUnion env) =
      .app (.code sec) (.choice payloads) :: args.map UnionCode.code := by
    simp only [probes, List.map_cons, HeadExpr.instantiateUnion, env, Fin.snoc_last, List.map_map,
      Function.comp_def]
    simpa only [env] using congrArg (UnionCode.app (.code sec) (.choice payloads) :: ·) hstack
  obtain ⟨result, cost, htrace, hrun, hle, halt⟩ :=
    HeadExposure.replay_union env fuel t probes (by rwa [he])
  have hsem (e : Fin (m + 1) → Behavior) :
      result.eval e ≤ applyList (e (Fin.last m)) ((etaPending m).map e) := by
    have hb := (Algebra.admissible_iff _ _).mp hadm (e (Fin.last m))
    change app (ofCode r) (app (ofCode sec) (e (Fin.last m))) ≤ _ at hb
    refine (htrace.sound e).trans ?_
    simp only [t, probes, HeadExpr.evalStack, HeadExpr.eval, List.map_cons, applyList,
      List.map_map, Function.comp_def]
    exact applyList_mono hb _
  cases result with
  | top =>
    have hz := hsem (fun _ => ⊥)
    rw [applyList_bot] at hz
    exact False.elim (not_le_of_gt bot_lt_top hz)
  | var v fields =>
    obtain ⟨rfl, hshape⟩ := head_spine_inversion m v fields hsem
    have hlt : cost < fuel := by
      rcases halt with hlt | htop | ⟨v, hv⟩
      · exact hlt
      · cases htop
      · change (HeadExpr.const r : HeadExpr (Fin (m + 1))) = .var v at hv
        cases hv
    have hargs : List.Forall₂ (OutOfUnion (cost - 1)) ((etaPending m).map env) args := by
      rw [hstack]
      exact OutOfUnion.list_refl _ _
    have hfields := outOfUnion_args (cost - 1) env
      (fun u v c => outOfUnion_projection_aux _ u v env c) hshape hargs
    have hr' : WithinUnion cost (.choice payloads) (fields.map (HeadExpr.instantiateUnion env)) := by
      simpa only [HeadResult.unionHead, HeadResult.unionStack, env, Fin.snoc_last] using hrun
    cases hr' with
    | choose hp hrun =>
      obtain ⟨k, hk, hr⟩ := OutOfUnion.observe' (OutOfUnion.refl cost _) hfields hrun
      exact ⟨_, hp, k, Nat.lt_of_le_of_lt hk hlt, hr⟩

/-- A pointwise family of clocked section probes is sufficient even when
the concrete retraction uses the input in multiple places. -/
theorem admissible_section_profile_cost {fuel : Nat} {r sec input : Code} {args : List Code}
    {payloads : Set Code} (hadm : Algebra.Admissible (ofCode r) (ofCode sec))
    (cover : ∀ m < fuel, ∀ probes, Within m input probes →
      ∃ p ∈ payloads, ∃ k, k ≤ m ∧ Within k (.app sec p) probes)
    (run : Within fuel r (input :: args)) :
    ∃ p ∈ payloads, ∃ k, k < fuel ∧ Within k p args := by
  obtain ⟨cost, hcost, hr⟩ := IntoUnion.observe_retraction cover run
  obtain ⟨p, hp, k, hk, hrun⟩ := section_union_projection_cost r sec hadm hr
  exact ⟨p, hp, k, Nat.lt_of_lt_of_le hk hcost, hrun⟩

end Hstar.Observation
