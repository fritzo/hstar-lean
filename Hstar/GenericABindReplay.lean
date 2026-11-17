module

public import Hstar.GenericABindProbePlan

/-! Local replay contracts for the field-box approximation. A plan preserves
one head branch under any further arguments and any retractions containing
its tests. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior
open ABindFieldBoxes

variable {ctor : Behavior}

def exprValue (ctor : Behavior) (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool) (t : Expr 0) : Behavior :=
  t.evalClosedWith ctor (atomValue budget r v)

def Replay (ctor : Behavior) (budget : Nat) (ts : Tests) (v : Nat → Bool)
    (t : Expr 0) (xs : List (Expr 0)) (h : Head) : Prop :=
  ∀ (r : Nat → Behavior), ts.Fits budget r → ∀ tail : List Behavior,
    applyList (headValue budget r v h.atom) (h.args.map (exprValue ctor budget r v) ++ tail) ≤
    applyList (exprValue ctor budget r v t)
      (xs.map (exprValue ctor budget r v) ++ h.binders.map (rigidValue budget v) ++ tail)

theorem Replay.useProbe {budget : Nat} {ts : Tests} {v : Nat → Bool}
    {t : Expr 0} {h : Head} (run : Replay ctor budget ts v t [] h)
    {r : Nat → Behavior} (hr : ts.Fits budget r) (probe : List Behavior)
    (hp : probe.take h.binders.length = h.binders.map (rigidValue budget v)) :
    applyList (headValue budget r v h.atom)
      (h.args.map (exprValue ctor budget r v) ++ probe.drop h.binders.length) ≤
    applyList (exprValue ctor budget r v t) probe := by
  simpa only [List.map_nil, List.nil_append, ← hp, List.take_append_drop] using
    run r hr (probe.drop h.binders.length)

def RunPlan (ctor : Behavior) (next : Nat) (t : Expr 0) (xs : List (Expr 0)) (h : Head) : Prop :=
  LiveAt next t → LiveStack next xs →
  ∃ minimum : Nat, ∀ budget : Nat, minimum ≤ budget → ∀ v : Nat → Bool,
    ∃ ts : Tests, ts.Planned budget ∧ Replay ctor budget ts v t xs h

def ForwardPlan (ctor : Behavior) (next : Nat) (t : Expr 0) (a : Nat) : Prop :=
  LiveAt next t → a < next →
  ∃ minimum : Nat, ∀ budget : Nat, minimum ≤ budget → ∀ v : Nat → Bool, v a = true →
    ∃ (ts : Tests) (d : Behavior), ts.Planned budget ∧
      PlannedTest ((Label.rigid a).width budget) d ∧
      ∀ r : Nat → Behavior, ts.Fits budget r → app d (exprValue ctor budget r v t) = ⊤

private theorem pack_payload (n : Nat) (x : Behavior) (fields : List Behavior) (hlen : fields.length = n) :
    applyList (app (pack n) x) (fields ++ [payloadSelector n]) = x := by
  obtain ⟨env, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields hlen
  rw [section_apply, payloadSelector_apply]

theorem payloadProbe {budget next last a : Nat} {t x : Expr 0} {zs : List Nat}
    {fields : List (Expr 0)} {ts : Tests} {v : Nat → Bool}
    (hlen : fields.length = zs.length) (hb : zs.length ≤ budget)
    (ht : LiveAt next t)
    (hs : Head.Live next last ⟨zs, some (.sec a), x :: fields⟩)
    (hx : Replay ctor budget ts (assignBinders v zs none) t [] ⟨zs, some (.sec a), x :: fields⟩)
    (r : Nat → Behavior) (hr : ts.Fits budget r) :
    exprValue ctor budget r v (x.round zs) ≤ app (r a) (exprValue ctor budget r v t) := by
  let n := (Label.sec a).width budget
  let u := assignBinders v zs none
  let probe := List.replicate n (⊤ : Behavior) ++ [payloadSelector n]
  have hw := (Label.sec a).width_gt budget
  have hzn : zs.length ≤ n := by dsimp [n]; omega
  have hp : probe.take zs.length = zs.map (rigidValue budget u) := by
    rw [assignBinders_none]
    simp [probe, List.take_append_of_le_length (show zs.length ≤ (List.replicate n (⊤ : Behavior)).length by simpa),
      hzn]
  have hh := hx.useProbe hr probe hp
  change applyList (pack n) (exprValue ctor budget r u x :: fields.map (exprValue ctor budget r u) ++
    probe.drop zs.length) ≤ applyList (exprValue ctor budget r u t) probe at hh
  rw [List.cons_append, applyList, show probe.drop zs.length =
      List.replicate (n - zs.length) (⊤ : Behavior) ++ [payloadSelector n] by
        simp [probe, List.drop_append_of_le_length (show zs.length ≤ (List.replicate n (⊤ : Behavior)).length by simpa)],
    ← List.append_assoc,
    pack_payload _ _ _ (by simp [hlen, Nat.add_sub_of_le hzn])] at hh
  have he : exprValue ctor budget r u t = exprValue ctor budget r v t := ht.eval_agree (assignBinders_agree hs v none)
  have hx' : exprValue ctor budget r v (x.round zs) = exprValue ctor budget r u x := hs.args.head.eval_round _ _ _ _
  rw [hx', ← he]
  exact hh.trans (by rw [← decode_apply]; exact app_mono (hr.1 a) le_rfl)


theorem mismatchProbe {budget next last : Nat} {t : Expr 0} {h : Head}
    {ts : Tests} {v : Nat → Bool} (target : Label)
    (ht : LiveAt next t) (hs : h.Live next last)
    (hb : h.binders.length ≤ budget) (ha : h.args.length ≤ budget)
    (hne : ¬ h.aligned target)
    (run : Replay ctor budget ts (assignBinders v h.binders none) t [] h) :
    ∃ d : Behavior, PlannedTest (target.width budget) d ∧
      ∀ r : Nat → Behavior, ts.Fits budget r → app d (exprValue ctor budget r v t) = ⊤ := by
  let u := assignBinders v h.binders none
  let initial := h.binders.map (rigidValue budget u)
  have hlen : initial.length = h.binders.length := List.length_map _
  obtain ⟨probe, hp, hk, htop⟩ := mismatch_probe budget target h initial hlen hb ha hne hs.bareRetract
  refine ⟨Algebra.comp div (stackMap probe), .arity hk, ?_⟩
  intro r hr
  have hv : exprValue ctor budget r u t = exprValue ctor budget r v t :=
    ht.eval_agree (assignBinders_agree hs v none)
  rw [Behavior.comp_apply, stackMap_apply, ← hv]
  have hh := run.useProbe hr probe (hlen ▸ hp)
  have he := htop ts r u (h.args.map (exprValue ctor budget r u)) hr (List.length_map _)
  rw [hlen] at he
  have hle : (⊤ : Behavior) ≤ applyList (exprValue ctor budget r u t) probe := by
    rw [he] at hh
    exact hh
  rw [_root_.le_top.antisymm hle, div_top]

theorem fieldProbe_take (n : Nat) (i : Fin n) (d : Behavior) (initial : List Behavior) :
    (fieldProbe n i d initial).take initial.length = initial := by
  simp [fieldProbe, completeFields, List.append_assoc]

theorem Replay.readField {budget : Nat} {t : Expr 0} {h : Head} {ts : Tests} {u : Nat → Bool}
    (run : Replay ctor budget ts u t [] h) {r : Nat → Behavior} (hr : ts.Fits budget r)
    (n : Nat) (i : Fin n) (d payload : Behavior) (fields : List (Expr 0)) (arg : Expr 0)
    (hlen : fields.length = h.binders.length) (hn : fields.length ≤ n)
    (harg : fields[i.val]? = some arg)
    (hshape : ∀ tail : List Behavior,
      applyList (headValue budget r u h.atom) (h.args.map (exprValue ctor budget r u) ++ tail) =
      applyList (app (pack n) payload) (fields.map (exprValue ctor budget r u) ++ tail)) :
    app d (exprValue ctor budget r u arg) ≤
      app (stackMap (fieldProbe n i d (h.binders.map (rigidValue budget u)))) (exprValue ctor budget r u t) := by
  let initial := h.binders.map (rigidValue budget u)
  let front := fields.map (exprValue ctor budget r u)
  let probe := fieldProbe n i d initial
  have hi : initial.length = h.binders.length := List.length_map _
  have hf : front.length = initial.length := by simp [front, initial, hlen]
  have he : probe.take h.binders.length = initial := by
    rw [← hi]
    exact fieldProbe_take n i d initial
  have hh := run.useProbe hr probe he
  rw [hshape, ← hi, fieldProbe_append_drop n i d initial front hf] at hh
  have hslot : front[i.val]? = some (exprValue ctor budget r u arg) := by
    simp [front, List.getElem?_map, harg]
  rw [fieldProbe_apply _ _ _ _ front (by simpa [front]) _ hslot] at hh
  rw [stackMap_apply]
  exact hh

end Hstar.GenericABind
