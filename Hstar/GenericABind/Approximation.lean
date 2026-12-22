module

public import Hstar.GenericABind.Adequacy
public import Hstar.GenericABind.Replay
import Hstar.GenericABind.RetractionPlan

/-! A finite head derivation has an exact SKJ witness for each live pair.
Widths come from the whole derivation, and tests are assembled before
either component is used. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior
open ABindFieldBoxes

variable {ctor : Behavior} [Packing]

variable (includePair : ∀ r s, Algebra.Admissible r s → Algebra.pair r s ≤ ctor)

omit [Packing] in
private theorem eval_s (f g x : Behavior) :
    app (app (app (ofCode .s) f) g) x = app (app f x) (app g x) := Algebra.s_apply _ _ _

omit [Packing] in
private theorem eval_k (x y : Behavior) : app (app (ofCode .k) x) y = x := k_apply _ _

omit [Packing] in
private theorem eval_i (x : Behavior) : app (ofCode .ident) x = x := by
  rw [primitive_i_eq, Observation.Behavior.identity_apply]

omit [Packing] in
private theorem eval_b (f g x : Behavior) :
    app (app (app (ofCode .compose) f) g) x = app f (app g x) := by
  rw [primitive_b_eq]
  exact Algebra.b_apply _ _ _

omit [Packing] in
private theorem eval_w (f x : Behavior) :
    app (app (ofCode .copy) f) x = app (app f x) x := by
  rw [primitive_w_eq]
  exact Algebra.w_apply _ _

omit [Packing] in
private theorem eval_j (x y : Behavior) : app (app (ofCode .j) x) y = x ⊔ y := j_apply _ _

omit [Packing] in
private theorem eval_top : ofCode .top = (⊤ : Behavior) := rfl

omit [Packing] in
private theorem eval_code_app (f x : Code) : ofCode (.app f x) = app (ofCode f) (ofCode x) := rfl

include includePair in
theorem Exposes.field_plan {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) : RunPlan ctor next t xs h := by
  refine Exposes.rec (motive_1 := fun n t xs _ h _ => RunPlan ctor n t xs h)
    (motive_2 := fun n t a _ _ => ForwardPlan ctor n t a)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _
    refine ⟨0, fun budget _ v => ⟨[], by simp [Tests.Planned], ?_⟩⟩
    intro r _ tail
    simp [Head.top, headValue, exprValue, Expr.evalClosedWith, Expr.denoteWith_code, eval_top, applyList_top]
  · intro _ a xs _ _ _
    refine ⟨0, fun budget _ v => ⟨[], by simp [Tests.Planned], ?_⟩⟩
    intro r _ tail
    simp [headValue, exprValue, Expr.evalClosedWith, Expr.denoteWith_atom]
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with
    | app hf ha =>
      obtain ⟨b, hb⟩ := ih hf (.cons ha hx)
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
        List.cons_append, applyList] using hr⟩
  · intro _ f x _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih (.code f) (.cons (.code x) hx)
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_code_app] using hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head))
      hx.tail.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_s] using hr⟩
  · intro _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih hx.head hx.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_k] using hr⟩
  · intro _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih hx.head hx.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_i] using hr⟩
  · intro _ _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_b] using hr⟩
  · intro _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, List.map_cons,
      List.cons_append, applyList, eval_w] using hr⟩
  · intro _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih hx.head hx.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    refine ⟨ts, hs, fun r hr' tail => (hr r hr' tail).trans ?_⟩
    simp only [exprValue, Expr.evalClosedWith, Expr.denoteWith_code, List.map_cons, List.cons_append, applyList, eval_j]
    exact applyList_mono le_sup_left _
  · intro _ _ _ _ _ _ _ ih _ hx
    obtain ⟨b, hb⟩ := ih hx.tail.head hx.tail.tail
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
    refine ⟨ts, hs, fun r hr' tail => (hr r hr' tail).trans ?_⟩
    simp only [exprValue, Expr.evalClosedWith, Expr.denoteWith_code, List.map_cons, List.cons_append, applyList, eval_j]
    exact applyList_mono le_sup_right _
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with
    | join ht _ =>
      obtain ⟨b, hb⟩ := ih ht hx
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      refine ⟨ts, hs, fun r hr' tail => (hr r hr' tail).trans ?_⟩
      simp only [exprValue, Expr.evalClosedWith, Expr.denoteWith_join]
      exact applyList_mono le_sup_left _
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with
    | join _ ht =>
      obtain ⟨b, hb⟩ := ih ht hx
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      refine ⟨ts, hs, fun r hr' tail => (hr r hr' tail).trans ?_⟩
      simp only [exprValue, Expr.evalClosedWith, Expr.denoteWith_join]
      exact applyList_mono le_sup_right _
  · intro next c xs _ h _ _ ih _ hx
    have hr : LiveAt (next + 1) (.atom (n := 0) (.rigid next)) := .atom _ (Nat.lt_succ_self _)
    obtain ⟨b, hb⟩ := ih (.code c) ((hx.weaken (Nat.le_succ next)).append (.cons hr (.nil _)))
    refine ⟨b, fun budget hbudget v => ?_⟩
    obtain ⟨ts, hs, hreplay⟩ := hb budget hbudget v
    exact ⟨ts, hs, by simpa only [Replay, Head.withBinder, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append, exprValue, Expr.evalClosedWith, Expr.denoteWith_atom,
      atomValue] using hreplay⟩
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with
    | lam hb =>
      obtain ⟨b, hb⟩ := ih (hb.beta hx.head) hx.tail
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      exact ⟨ts, hs, by simpa only [Replay, exprValue, Expr.evalClosedWith, Expr.denoteWith_beta,
        List.map_cons, List.cons_append, applyList] using hr⟩
  · intro next _ _ _ _ ih ht _
    cases ht with
    | lam hb =>
      have hv : LiveAt (next + 1) (.atom (n := 0) (.rigid next)) := .atom _ (Nat.lt_succ_self _)
      obtain ⟨b, hb⟩ := ih ((hb.weaken (Nat.le_succ next)).beta hv) (.nil _)
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      exact ⟨ts, hs, by simpa only [Replay, Head.withBinder, exprValue, Expr.evalClosedWith,
        Expr.denoteWith_beta, Expr.denoteWith_atom, atomValue, List.map_nil, List.nil_append,
        List.map_cons, List.cons_append, applyList] using hr⟩
  · intro next _ _ _ _ _ ih ht hx
    cases ht with
    | bind hb =>
      obtain ⟨b, hb⟩ := ih hb.openPair (hx.weaken (Nat.le_succ next))
      refine ⟨b, fun budget hbudget v => ?_⟩
      obtain ⟨ts, hs, hr⟩ := hb budget hbudget v
      refine ⟨ts, hs, fun r hr' tail => (hr r hr' tail).trans ?_⟩
      exact applyList_mono (Expr.denoteWith_openPair_le _ next _ (includePair _ _ (hr'.2.2 next))) _
  · intro _ _ _ _ _ _ run hmis ih
    exact plan_mismatch run hmis ih
  · intro _ _ _ _ _ _ _ _ _ _ run hlen _ iht ihx
    exact plan_payload run hlen iht ihx
  · intro _ _ _ _ _ _ _ _ _ _ _ _ run hlen harg hname _ iht iharg
    exact plan_forwarding run hlen harg hname iht iharg
  · intro _ _ _ _ _ run hne ih
    exact plan_bad_mismatch run hne ih
  · intro _ _ _ _ _ _ _ _ _ run hhead hlen harg hname _ iht iharg
    exact plan_bad_field run hhead hlen harg hname iht iharg

include includePair in
theorem BadForward.field_plan {next last a : Nat} {t : Expr 0}
    (run : BadForward next t a last) : ForwardPlan ctor next t a := by
  refine BadForward.rec (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun n t a _ _ => ForwardPlan ctor n t a)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals try solve | intros; exact True.intro
  · intro _ _ _ _ _ exposure hne _
    exact plan_bad_mismatch exposure hne (exposure.field_plan includePair)
  · intro _ _ _ _ _ _ _ _ _ exposure hhead hlen harg hname _ _ iharg
    exact plan_bad_field exposure hhead hlen harg hname (exposure.field_plan includePair) iharg

include includePair in
/-- A structural defect has a concrete discriminator with a shared exact
assignment. The rigid target is interpreted as a field box of BOT. -/
theorem BadForward.exact_discriminator {next last a : Nat} {t : Expr 0}
    (run : BadForward next t a last) (ht : LiveAt next t) (ha : a < next) :
    ∃ (budget : Nat) (tests : Tests) (d : Behavior), tests.Safe budget ∧
      app d (rigidValue budget (fun i => i == a) a) = ⊥ ∧
      app d (exprValue ctor budget (tests.realize budget) (fun i => i == a) t) = ⊤ := by
  obtain ⟨budget, hb⟩ := run.field_plan includePair ht ha
  let v : Nat → Bool := fun i => i == a
  have hv : v a = true := by simp [v]
  obtain ⟨tests, d, hs, hkill, htop⟩ := hb budget le_rfl v hv
  exact ⟨budget, tests, d, hs.safe, by simpa [rigidValue] using hkill.kills,
    htop _ (Tests.realize_fits hs.safe)⟩

include includePair in
/-- Above a fixed threshold every budget realizes the same run, even
when additional safe tests are included in the assignment. -/
theorem Exposes.eventually_realized_with_plan {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hxs : LiveStack next xs)
    (lower : Nat) (extra : Nat → Tests) (safe : ∀ budget, lower ≤ budget → (extra budget).Safe budget) :
    ∃ b, ∀ budget : Nat, b ≤ budget → ∃ ts : Tests, lower ≤ budget ∧
      ts.Planned budget ∧ (ts ++ extra budget).Safe budget ∧
      applyList (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false) t)
        (xs.map (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false))) ≠ ⊥ := by
  have hs := run.live ht hxs
  obtain ⟨minimum, hmin⟩ := run.field_plan includePair ht hxs
  refine ⟨max (max lower minimum) (max h.binders.length h.args.length), ?_⟩
  intro budget hb
  let v : Nat → Bool := fun _ => false
  obtain ⟨ts, hsafe, replay⟩ := hmin budget (by omega) v
  have hlo : lower ≤ budget := by omega
  have hsafe' := Tests.safe_append hsafe.safe (safe budget hlo)
  let r := (ts ++ extra budget).realize budget
  have hf : ts.Fits budget r := (Tests.realize_fits hsafe').left
  let initial := h.binders.map (rigidValue budget v)
  have hi : initial.length = h.binders.length := List.length_map _
  have hne : ¬ h.aligned (.sec last) := by
    intro ha
    have hh := hs.atom (.sec last) ha.1
    exact (Nat.lt_irrefl last) hh
  obtain ⟨probe, _, _, htop⟩ := mismatch_probe budget (.sec last) h initial hi
    (by omega) (by omega) hne hs.bareRetract
  have hh := replay r hf (probe.drop initial.length)
  rw [htop ts r v _ hf (List.length_map _)] at hh
  refine ⟨ts, hlo, hsafe, hsafe', ?_⟩
  intro hz
  rw [List.append_assoc, applyList_append, hz, applyList_bot] at hh
  exact not_le_of_gt bot_lt_top hh

include includePair in
/-- Additional safe tests can share the exact pair of a finite successful run.
The run remains valid under the enlarged assignment. -/
theorem Exposes.realized_with_plan {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hxs : LiveStack next xs)
    (lower : Nat) (extra : Nat → Tests) (safe : ∀ budget, lower ≤ budget → (extra budget).Safe budget) :
    ∃ (budget : Nat) (ts : Tests), lower ≤ budget ∧ ts.Planned budget ∧ (ts ++ extra budget).Safe budget ∧
      applyList (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false) t)
        (xs.map (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false))) ≠ ⊥ := by
  obtain ⟨b, h⟩ := run.eventually_realized_with_plan includePair ht hxs lower extra safe
  exact ⟨b, h b le_rfl⟩

include includePair in
theorem Exposes.realized_with {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hxs : LiveStack next xs)
    (lower : Nat) (extra : Nat → Tests) (safe : ∀ budget, lower ≤ budget → (extra budget).Safe budget) :
    ∃ (budget : Nat) (ts : Tests), lower ≤ budget ∧ (ts ++ extra budget).Safe budget ∧
      applyList (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false) t)
        (xs.map (exprValue ctor budget ((ts ++ extra budget).realize budget) (fun _ => false))) ≠ ⊥ := by
  obtain ⟨budget, ts, hl, _, hs, hr⟩ := run.realized_with_plan includePair ht hxs lower extra safe
  exact ⟨budget, ts, hl, hs, hr⟩

include includePair in
/-- A finite successful flat run retains one exact pair for each live name. -/
theorem Exposes.realized {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hxs : LiveStack next xs) :
    ∃ (budget : Nat) (ts : Tests), ts.Safe budget ∧
      applyList (exprValue ctor budget (ts.realize budget) (fun _ => false) t)
        (xs.map (exprValue ctor budget (ts.realize budget) (fun _ => false))) ≠ ⊥ := by
  obtain ⟨budget, ts, _, hs, hr⟩ := run.realized_with includePair ht hxs 0 (fun _ => [])
    (fun b _ => Tests.safe_nil b)
  simp only [List.append_nil] at hs hr
  exact ⟨budget, ts, hs, hr⟩

theorem callback_eventually_planned (f : Term) (xs : List Term) (h : CallbackConverges f xs) :
    ∃ b, ∀ budget : Nat, b ≤ budget →
    let n := (Label.sec 0).width budget
    ∃ tests : List Behavior, (∀ d ∈ tests, PlannedTest n d) ∧
      applyList (app (app (Algebra.denote f) (Packing.retraction n tests)) (Packing.sec n))
        (xs.map Algebra.denote) ≠ ⊥ := by
  obtain ⟨_, _, run⟩ := h
  have hflat : LiveStack 1 (xs.map (fun x => .code (.ofTerm x))) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact .code _
  have ht : LiveAt 1 (n := 0) (.app (.app (.code (.ofTerm f)) (.atom (.retract 0))) (.atom (.sec 0))) :=
    .app (.app (.code _) (.atom _ (by decide))) (.atom _ (by decide))
  obtain ⟨b, hb⟩ := run.eventually_realized_with_plan (ctor := Top.top)
    (fun _ _ _ => _root_.le_top) ht hflat 0
    (fun _ => []) (fun b _ => Tests.safe_nil b)
  refine ⟨b, fun budget hbudget => ?_⟩
  obtain ⟨ts, _, hplan, _, hpos⟩ := hb budget hbudget
  simp only [List.append_nil] at hpos
  refine ⟨ts.forName 0, ?_, ?_⟩
  · intro d hd
    obtain ⟨⟨a, test⟩, hmem, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm, he⟩ := List.mem_filter.mp hmem
    have : a = 0 := by simpa only [beq_iff_eq] using he
    subst a
    exact hplan (0, test) hm
  · have hmap : xs.map (fun x => ofCode (.ofTerm x)) = xs.map (Algebra.denote : Term → Behavior) := by
      apply List.map_congr_left
      intro x _
      exact (Behavior.denote_eq x).symm
    simpa only [exprValue, Expr.evalClosedWith, Expr.denoteWith_app, Expr.denoteWith_code, Expr.denoteWith_atom, atomValue, List.map_map, Function.comp_def, hmap,
      Behavior.denote_eq, Tests.realize] using hpos

theorem callback_planned_approximation (f : Term) (xs : List Term) (h : CallbackConverges f xs) :
    ∃ (n : Nat) (tests : List Behavior), 0 < n ∧ (∀ d ∈ tests, PlannedTest n d) ∧
      applyList (app (app (Algebra.denote f) (Packing.retraction n tests)) (Packing.sec n))
        (xs.map Algebra.denote) ≠ ⊥ := by
  obtain ⟨b, hb⟩ := callback_eventually_planned f xs h
  obtain ⟨tests, hp, hr⟩ := hb b le_rfl
  exact ⟨(Label.sec 0).width b, tests, by have := (Label.sec 0).width_gt b; omega, hp, hr⟩

theorem callback_safe_approximation (f : Term) (xs : List Term) (h : CallbackConverges f xs) :
    ∃ (n : Nat) (tests : List Behavior), (∀ d ∈ tests, Packing.SafeTest n d) ∧
      applyList (app (app (Algebra.denote f) (Packing.retraction n tests)) (Packing.sec n))
        (xs.map Algebra.denote) ≠ ⊥ := by
  obtain ⟨n, tests, _, hp, hr⟩ := callback_planned_approximation f xs h
  exact ⟨n, tests, fun d hd => (hp d hd).safe, hr⟩

theorem callback_exact_approximation (f : Term) (xs : List Term) (h : CallbackConverges f xs) :
    ∃ r s : Behavior, Algebra.comp r s = Algebra.denote .identity ∧
      applyList (app (app (Algebra.denote f) r) s) (xs.map Algebra.denote) ≠ ⊥ := by
  obtain ⟨n, tests, hs, hr⟩ := callback_safe_approximation f xs h
  exact ⟨Packing.retraction n tests, Packing.sec n, Packing.retraction_exact n tests hs, hr⟩

theorem approximation : Approximation := by
  intro f xs h
  obtain ⟨r, s, he, hs⟩ := callback_exact_approximation f xs h
  exact ⟨r, s, he.le, hs⟩

end Hstar.GenericABind
