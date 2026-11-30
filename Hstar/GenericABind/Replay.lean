module

public import Hstar.GenericABind.ProbePlan

/-! Local replay contracts for the field-box approximation. A plan preserves
one head branch under any further arguments and any retractions containing
its tests. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior
open ABindFieldBoxes

variable {ctor : Behavior} [Packing]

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
      Discriminator ((Label.rigid a).width budget) d ∧
      ∀ r : Nat → Behavior, ts.Fits budget r → app d (exprValue ctor budget r v t) = ⊤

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
  let probe := List.replicate n (Top.top : Behavior) ++ Packing.payload n
  have hw := (Label.sec a).width_gt budget
  have hzn : zs.length ≤ n := by dsimp [n]; omega
  have hp : probe.take zs.length = zs.map (rigidValue budget u) := by
    rw [assignBinders_none]
    simp [probe, List.take_append_of_le_length (show zs.length ≤ (List.replicate n (⊤ : Behavior)).length by simpa),
      hzn]
  have hh := hx.useProbe hr probe hp
  change applyList (Packing.sec n) (exprValue ctor budget r u x :: fields.map (exprValue ctor budget r u) ++
    probe.drop zs.length) ≤ applyList (exprValue ctor budget r u t) probe at hh
  rw [List.cons_append, applyList, show probe.drop zs.length =
      List.replicate (n - zs.length) (Top.top : Behavior) ++ Packing.payload n by
        simp [probe, List.drop_append_of_le_length (show zs.length ≤ (List.replicate n (⊤ : Behavior)).length by simpa)],
    ← List.append_assoc,
    Packing.sec_payload _ (by simp [hlen, Nat.add_sub_of_le hzn])] at hh
  have he : exprValue ctor budget r u t = exprValue ctor budget r v t := ht.eval_agree (assignBinders_agree hs v none)
  have hx' : exprValue ctor budget r v (x.round zs) = exprValue ctor budget r u x := hs.args.head.eval_round _ _ _ _
  rw [hx', ← he]
  exact hh.trans (by rw [← Packing.decode_apply]; exact app_mono (hr.1 a) le_rfl)


omit [Packing] in
theorem Label.index_le_atom (l : Label) : l.index ≤ 2 * l.atom.index + 1 := by
  cases l <;> simp [Label.atom, Atom.index]

theorem mismatchProbe {budget next last : Nat} {t : Expr 0} {h : Head}
    {ts : Tests} {v : Nat → Bool} (target : Label)
    (ht : LiveAt next t) (hs : h.Live next last)
    (hb : h.binders.length ≤ budget) (ha : h.args.length ≤ budget) (hlast : 2 * last ≤ budget)
    (hne : ¬ h.aligned target)
    (run : Replay ctor budget ts (assignBinders v h.binders none) t [] h) :
    ∃ d : Behavior, Discriminator (target.width budget) d ∧
      ∀ r : Nat → Behavior, ts.Fits budget r → app d (exprValue ctor budget r v t) = ⊤ := by
  let u := assignBinders v h.binders none
  have hidx : ∀ l : Label, h.atom = some l.atom → l.index ≤ budget := by
    intro l hl
    have := hs.atom l.atom hl
    have := l.index_le_atom
    omega
  obtain ⟨d, probe, hd, hp, hdt, htop⟩ := mismatch_reject budget target h hb ha hne hs.bareRetract hidx
  refine ⟨d, hd, ?_⟩
  intro r hr
  have hv : exprValue ctor budget r u t = exprValue ctor budget r v t :=
    ht.eval_agree (assignBinders_agree hs v none)
  rw [← hv]
  apply hdt
  have hp' : probe.take h.binders.length = h.binders.map (rigidValue budget u) := by
    rw [hp, assignBinders_none]
  have hh := run.useProbe hr probe hp'
  have he := htop ts r u (h.args.map (exprValue ctor budget r u)) hr (List.length_map _)
  rw [he] at hh
  exact _root_.le_top.antisymm hh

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
      applyList (app (Packing.sec n) payload) (fields.map (exprValue ctor budget r u) ++ tail)) :
    applyList (app d (exprValue ctor budget r u arg)) (Packing.fieldPost n i) ≤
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
