module

public import Hstar.GenericABind.Replay

/-! Replay of retraction branches, retaining a single accumulated set of
tests for every occurrence of a pair. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

variable {ctor : Behavior} [Packing]

private theorem replay_top_of_retract {budget a : Nat} {tests : Tests} {v : Nat → Bool}
    {t : Expr 0} {xs : List (Expr 0)}
    (ht : ∀ r : Nat → Behavior, tests.Fits budget r → app (r a) (exprValue ctor budget r v t) = ⊤) :
    Replay ctor budget tests v (.atom (.retract a)) (t :: xs) .top := by
  intro r hr tail
  simp only [Head.top, List.map_nil, List.nil_append, headValue, Option.elim_none, applyList_top,
    exprValue, Expr.evalClosedWith, Expr.denoteWith_atom, atomValue, List.map_cons, List.cons_append, List.append_nil, applyList]
  rw [show app (r a) (Expr.denoteWith ctor (atomValue budget r v) Fin.elim0 t) = ⊤ from ht r hr, applyList_top]

theorem plan_mismatch {next last a : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t [] last h) (hmis : ¬ h.matches a)
    (ih : RunPlan ctor next t [] h) : RunPlan ctor next (.atom (.retract a)) (t :: xs) .top := by
  intro _ hx
  have ht := hx.head
  have hs := run.live ht (.nil _)
  obtain ⟨minimum, hm⟩ := ih ht (.nil _)
  refine ⟨max minimum (max (2 * last) (max h.binders.length h.args.length)), ?_⟩
  intro budget hb v
  obtain ⟨tests, hsafe, hreplay⟩ := hm budget (by omega) (assignBinders v h.binders none)
  obtain ⟨d, hd, htop⟩ := mismatchProbe (.sec a) ht hs (by omega) (by omega) (by omega) hmis hreplay
  rcases hd with rfl | hd
  · refine ⟨tests, hsafe, replay_top_of_retract ?_⟩
    intro r hr
    exact _root_.le_top.antisymm ((htop r hr).symm.le.trans (app_mono (hr.1 a) le_rfl))
  · refine ⟨(a, d) :: tests, hsafe.cons hd, replay_top_of_retract ?_⟩
    intro r hr
    exact _root_.le_top.antisymm ((htop r hr.tail).symm.le.trans (app_mono hr.head le_rfl))

theorem plan_payload {next mid a : Nat} {t x : Expr 0} {xs fields : List (Expr 0)}
    {zs : List Nat} {h : Head}
    (run : Exposes next t [] mid ⟨zs, some (.sec a), x :: fields⟩)
    (hlen : fields.length = zs.length)
    (iht : RunPlan ctor next t [] ⟨zs, some (.sec a), x :: fields⟩)
    (ihx : RunPlan ctor mid (x.round zs) xs h) :
    RunPlan ctor next (.atom (.retract a)) (t :: xs) h := by
  intro _ hstack
  have hs := run.live hstack.head (.nil _)
  obtain ⟨bt, hbt⟩ := iht hstack.head (.nil _)
  obtain ⟨bx, hbx⟩ := ihx (hs.args.head.round _) (hstack.tail.weaken hs.advance)
  refine ⟨max zs.length (max bt bx), ?_⟩
  intro budget hb v
  obtain ⟨tt, ht, rt⟩ := hbt budget (by omega) (assignBinders v zs none)
  obtain ⟨tx, hx, rx⟩ := hbx budget (by omega) v
  refine ⟨tt ++ tx, ht.append hx, ?_⟩
  intro r hr tail
  have hl := payloadProbe hlen (by omega) hstack.head hs rt r hr.left
  apply (rx r hr.right tail).trans
  simp only [List.map_cons, List.cons_append, applyList]
  simpa only [exprValue, Expr.evalClosedWith, Expr.denoteWith_atom, atomValue] using
    applyList_mono hl (xs.map (exprValue ctor budget r v) ++ h.binders.map (rigidValue budget v) ++ tail)

theorem plan_forwarding {next mid a i name : Nat} {t x arg : Expr 0}
    {xs fields : List (Expr 0)} {zs : List Nat}
    (run : Exposes next t [] mid ⟨zs, some (.sec a), x :: fields⟩)
    (hlen : fields.length = zs.length)
    (harg : fields[i]? = some arg) (hname : zs[i]? = some name)
    (iht : RunPlan ctor next t [] ⟨zs, some (.sec a), x :: fields⟩)
    (iharg : ForwardPlan ctor mid (arg.round (zs.filter (· != name))) name) :
    RunPlan ctor next (.atom (.retract a)) (t :: xs) .top := by
  intro _ hstack
  have ht := hstack.head
  have hs := run.live ht (.nil _)
  have hname' := List.mem_of_getElem? hname
  have ha := hs.args.tail arg (List.mem_of_getElem? harg)
  obtain ⟨bt, hbt⟩ := iht ht (.nil _)
  obtain ⟨bf, hbf⟩ := iharg (ha.round _) (hs.fresh name hname').2
  refine ⟨max zs.length (max bt bf), ?_⟩
  intro budget hb v
  let n := (Label.sec a).width budget
  have hw := (Label.sec a).width_gt budget
  have hiz : i < zs.length := (List.getElem?_eq_some_iff.mp hname).choose
  let j : Fin n := ⟨i, by dsimp [n]; omega⟩
  let u := assignBinders v zs (some name)
  let initial := zs.map (rigidValue budget u)
  obtain ⟨tt, hsafeT, rt⟩ := hbt budget (by omega) u
  obtain ⟨tf, d, hsafeF, hd, htop⟩ := hbf budget (by omega) u (assignBinders_focus hname')
  let test := stackMap (fieldProbe n j d initial)
  have htest : PlannedTest n test :=
    .ofDiscriminator j (by simp [initial, n]; omega) (by have := (Label.rigid name).width_gt budget; omega)
      (assignBinders_slot budget v zs i name hname) hd
  refine ⟨(a, test) :: (tt ++ tf), (hsafeT.append hsafeF).cons htest,
    replay_top_of_retract ?_⟩
  intro r hr
  have hv := ht.eval_agree (ctor := ctor) (w := budget) (r := r) (assignBinders_agree hs v (some name))
  have hinert := ha.eval_round_inert (ctor := ctor) (w := budget) (r := r) (assignBinders_round_inert v zs name)
  have hd : app d (exprValue ctor budget r u arg) = ⊤ := by
    have hh := htop r hr.tail.right
    rwa [exprValue, hinert] at hh
  have hh := rt.readField hr.tail.left n j d (exprValue ctor budget r u x) fields arg
    hlen (by dsimp [n]; omega) harg (fun _ => rfl)
  apply _root_.le_top.antisymm
  rw [hd, applyList_top, show exprValue ctor budget r u t = exprValue ctor budget r v t from hv] at hh
  exact hh.trans (app_mono hr.head le_rfl)

theorem plan_bad_mismatch {next last name : Nat} {t : Expr 0} {h : Head}
    (run : Exposes next t [] last h)
    (hne : h.atom ≠ some (.rigid name) ∨ h.args.length ≠ h.binders.length)
    (ih : RunPlan ctor next t [] h) : ForwardPlan ctor next t name := by
  intro ht _
  have hs := run.live ht (.nil _)
  obtain ⟨b, hb⟩ := ih ht (.nil _)
  refine ⟨max b (max (2 * last) (max h.binders.length h.args.length)), ?_⟩
  intro budget hb' v _
  obtain ⟨ts, hsafe, hreplay⟩ := hb budget (by omega) (assignBinders v h.binders none)
  have hn : ¬ h.aligned (.rigid name) := by
    intro ha
    rcases hne with hm | hm
    · exact hm ha.1
    · exact hm (by simpa [Label.payloadArity] using ha.2)
  obtain ⟨d, hd, htop⟩ := mismatchProbe (.rigid name) ht hs (by omega) (by omega) (by omega) hn hreplay
  exact ⟨ts, d, hsafe, hd, htop⟩

theorem plan_bad_field {next mid a i name : Nat} {t arg : Expr 0} {h : Head}
    (run : Exposes next t [] mid h)
    (hhead : h.atom = some (.rigid a)) (hlen : h.args.length = h.binders.length)
    (harg : h.args[i]? = some arg) (hname : h.binders[i]? = some name)
    (iht : RunPlan ctor next t [] h)
    (iharg : ForwardPlan ctor mid (arg.round (h.binders.filter (· != name))) name) :
    ForwardPlan ctor next t a := by
  intro ht ha
  have hs := run.live ht (.nil _)
  have hname' := List.mem_of_getElem? hname
  have hx := hs.args arg (List.mem_of_getElem? harg)
  obtain ⟨bt, hbt⟩ := iht ht (.nil _)
  obtain ⟨bf, hbf⟩ := iharg (hx.round _) (hs.fresh name hname').2
  refine ⟨max h.binders.length (max bt bf), ?_⟩
  intro budget hb v hva
  let n := (Label.rigid a).width budget
  have hw := (Label.rigid a).width_gt budget
  have hiz : i < h.binders.length := (List.getElem?_eq_some_iff.mp hname).choose
  let j : Fin n := ⟨i, by dsimp [n]; omega⟩
  let u := assignBinders v h.binders (some name)
  let initial := h.binders.map (rigidValue budget u)
  obtain ⟨tt, hsafeT, rt⟩ := hbt budget (by omega) u
  obtain ⟨tf, d, hsafeF, hd, htop⟩ := hbf budget (by omega) u (assignBinders_focus hname')
  let test := stackMap (fieldProbe n j d initial)
  have htest : PlannedTest n test :=
    .ofDiscriminator j (by simp [initial, n]; omega) (by have := (Label.rigid name).width_gt budget; omega)
      (assignBinders_slot budget v h.binders i name hname) hd
  refine ⟨tt ++ tf, test, hsafeT.append hsafeF, Or.inr htest, ?_⟩
  intro r hr
  have hv := ht.eval_agree (ctor := ctor) (w := budget) (r := r) (assignBinders_agree hs v (some name))
  have hgood : u a = true := (assignBinders_agree hs v (some name) a ha).trans hva
  have hinert := hx.eval_round_inert (ctor := ctor) (w := budget) (r := r) (assignBinders_round_inert v h.binders name)
  have hd : app d (exprValue ctor budget r u arg) = ⊤ := by
    have hh := htop r hr.right
    rwa [exprValue, hinert] at hh
  have hh := rt.readField hr.left n j d ⊥ h.args arg hlen (by dsimp [n]; omega) harg (fun _ => by
    simp [hhead, headValue, atomValue, rigidValue, hgood, n])
  rw [hd, applyList_top, show exprValue ctor budget r u t = exprValue ctor budget r v t from hv] at hh
  exact _root_.le_top.antisymm hh

end Hstar.GenericABind
