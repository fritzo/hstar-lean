module

public import Hstar.GenericABindFieldModel

/-! Select an arity clock or one forwarding field from a head observation. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

def Label.atom : Label → Atom
  | .sec a => .sec a
  | .rigid a => .rigid a

def Label.payloadArity : Label → Nat
  | .sec _ => 1
  | .rigid _ => 0

theorem Label.payloadArity_le (a : Label) : a.payloadArity ≤ 1 := by cases a <;> simp [Label.payloadArity]

def Head.aligned (h : Head) (target : Label) : Prop :=
  h.atom = some target.atom ∧ h.args.length = h.binders.length + target.payloadArity

def headValue (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool) (a : Option Atom) : Behavior :=
  a.elim ⊤ (atomValue budget r v)

private theorem marker_top (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool)
    (tag : Label) (xs : List Behavior)
    (hx : xs[tag.width budget + tag.payloadArity]? = some ⊤) :
    applyList (atomValue budget r v tag.atom) xs = ⊤ := by
  cases tag with
  | sec a =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      apply pack_stack_top
      simpa only [Label.payloadArity, List.getElem?_cons_succ] using hx
  | rigid a =>
    by_cases ha : v a = true
    · simp only [Label.atom, atomValue, rigidValue, ha, ite_true]
      exact pack_stack_top _ _ (by simpa only [Label.payloadArity, Nat.add_zero] using hx)
    · simp [Label.atom, atomValue, rigidValue, ha, applyList_top]

private theorem marker_mismatch (budget : Nat) (target actual : Label)
    (initial : List Behavior) (m : Nat) (hl : initial.length ≤ budget) (hm : m ≤ budget)
    (hne : actual ≠ target ∨ m ≠ initial.length + target.payloadArity) :
    ∃ probe : List Behavior,
      probe.take initial.length = initial ∧ probe[target.width budget]? = some ⊥ ∧
      ∀ (r : Nat → Behavior) (v : Nat → Bool) (front : List Behavior),
        front.length = m →
        applyList (atomValue budget r v actual.atom) (front ++ probe.drop initial.length) = ⊤ := by
  let raw := actual.width budget + actual.payloadArity
  let live := initial.length + (raw - m)
  have hk := target.width_gt budget
  have hraw := actual.width_gt budget
  have hpa := actual.payloadArity_le
  have hne' : live ≠ target.width budget := by
    intro he
    have hshift : actual.width budget + (actual.payloadArity + initial.length) =
        target.width budget + m := by
      dsimp [live, raw] at he
      omega
    by_cases ht : actual = target
    · subst actual
      rcases hne with hh | hh
      · exact hh rfl
      · exact hh (by omega)
    · exact Label.width_separated ht (by omega) (by omega) hshift
  let probe := clock initial (target.width budget) live
  refine ⟨probe, clock_prefix _ _ _, clock_kill _ _ _ (by omega), ?_⟩
  intro r v front hf
  apply marker_top
  rw [List.getElem?_append_right (by omega), List.getElem?_drop, hf]
  change probe[live]? = some ⊤
  exact clock_live _ _ _ (by dsimp [live]; omega) hne'

/-- The probe kills the target marker or unmodified section, and sends
any differently headed or misaligned spine to TOP. Its construction
uses only the head tag, arities, and the supplied lambda values. -/
theorem mismatch_probe (budget : Nat) (target : Label) (h : Head) (initial : List Behavior)
    (hl : initial.length = h.binders.length) (hb : h.binders.length ≤ budget)
    (ha : h.args.length ≤ budget) (hmis : ¬ h.aligned target)
    (hbare : ∀ a, h.atom = some (.retract a) → h.args = []) :
    ∃ probe : List Behavior,
      probe.take initial.length = initial ∧ probe[target.width budget]? = some ⊥ ∧
      ∀ (ts : Tests) (r : Nat → Behavior) (v : Nat → Bool) (front : List Behavior),
        ts.Fits budget r → front.length = h.args.length →
        applyList (headValue budget r v h.atom) (front ++ probe.drop initial.length) = ⊤ := by
  have hw := target.width_gt budget
  cases he : h.atom with
  | none =>
    exact ⟨clock initial _ 0, clock_prefix _ _ _, clock_kill _ _ _ (by omega),
      fun _ _ _ _ _ _ => applyList_top _⟩
  | some atom =>
    cases atom with
    | retract a =>
      have hnil := hbare a he
      let probe := clock initial (target.width budget) initial.length
      refine ⟨probe, clock_prefix _ _ _, clock_kill _ _ _ (by omega), ?_⟩
      intro ts r v front hfit hf
      have hz : front = [] := List.length_eq_zero_iff.mp (by simp [hf, hnil])
      rw [hz, List.nil_append]
      change applyList (r a) (probe.drop initial.length) = _
      have hc : probe[initial.length]? = some ⊤ :=
        clock_live initial (target.width budget) initial.length le_rfl (by omega)
      obtain ⟨ht, ht'⟩ := List.getElem?_eq_some_iff.mp hc
      rw [List.drop_eq_getElem_cons ht, ht', applyList, hfit.top a, applyList_top]
    | sec a =>
      have hm : Label.sec a ≠ target ∨ h.args.length ≠ initial.length + target.payloadArity := by
        by_cases hh : Label.sec a = target
        · exact Or.inr (fun hlen => hmis ⟨he.trans (congrArg (fun x => some x.atom) hh), hlen.trans (by rw [hl])⟩)
        · exact Or.inl hh
      obtain ⟨probe, hp, hk, hx⟩ := marker_mismatch budget target (.sec a) initial
        h.args.length (hl ▸ hb) ha hm
      refine ⟨probe, hp, hk, ?_⟩
      intro _ r v front _ hf
      exact hx r v front hf
    | rigid a =>
      have hm : Label.rigid a ≠ target ∨ h.args.length ≠ initial.length + target.payloadArity := by
        by_cases hh : Label.rigid a = target
        · exact Or.inr (fun hlen => hmis ⟨he.trans (congrArg (fun x => some x.atom) hh), hlen.trans (by rw [hl])⟩)
        · exact Or.inl hh
      obtain ⟨probe, hp, hk, hx⟩ := marker_mismatch budget target (.rigid a) initial
        h.args.length (hl ▸ hb) ha hm
      refine ⟨probe, hp, hk, ?_⟩
      intro _ r v front _ hf
      exact hx r v front hf


def completeFields (n : Nat) (front : List Behavior) : List Behavior :=
  front ++ List.replicate (n - front.length) ⊤

theorem completeFields_length {n : Nat} {front : List Behavior} (h : front.length ≤ n) :
    (completeFields n front).length = n := by
  simp [completeFields, Nat.add_sub_of_le h]

theorem completeFields_slot (n : Nat) (front : List Behavior) {i : Nat} {x : Behavior}
    (h : front[i]? = some x) : (completeFields n front)[i]? = some x := by
  rw [completeFields, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

def fieldProbe (n : Nat) (i : Fin n) (d : Behavior) (initial : List Behavior) : List Behavior :=
  completeFields n initial ++ [fieldSelectorAt n i d]

theorem fieldProbe_append_drop (n : Nat) (i : Fin n) (d : Behavior)
    (initial front : List Behavior) (hlen : front.length = initial.length) :
    front ++ (fieldProbe n i d initial).drop initial.length = fieldProbe n i d front := by
  simp [fieldProbe, completeFields, List.append_assoc, hlen]

theorem fieldProbe_apply (n : Nat) (i : Fin n) (d x : Behavior) (front : List Behavior)
    (hlen : front.length ≤ n) (y : Behavior) (hy : front[i.val]? = some y) :
    applyList (app (pack n) x) (fieldProbe n i d front) = app d y := by
  rw [fieldProbe, pack_stack _ _ _ _ [] (completeFields_length hlen)]
  change applyList (app (fieldSelectorAt n i d) x) (completeFields n front) = _
  exact fieldSelectorAt_apply n i d x _ (completeFields_length hlen) y
    (completeFields_slot n front hy)

theorem fieldProbe_kills (n : Nat) (i : Fin n) (d : Behavior) (initial : List Behavior)
    (hlen : initial.length ≤ n) (y : Behavior) (hy : initial[i.val]? = some y)
    (hz : app d y = ⊥) : SafeTest n (stackMap (fieldProbe n i d initial)) := by
  intro x
  rw [stackMap_apply, fieldProbe_apply n i d x initial hlen y hy, hz]

theorem assignBinders_slot (budget : Nat) (v : Nat → Bool) (zs : List Nat) (i a : Nat)
    (ha : zs[i]? = some a) :
    (zs.map (rigidValue budget (assignBinders v zs (some a))))[i]? =
      some (app (pack ((Label.rigid a).width budget)) ⊥) := by
  rw [List.getElem?_map, ha]
  simp [rigidValue, assignBinders_focus (List.mem_of_getElem? ha)]

theorem assignBinders_round_inert (v : Nat → Bool) (zs : List Nat) (a : Nat) :
    ∀ name ∈ zs.filter (· != a), assignBinders v zs (some a) name = false := by
  intro name h
  obtain ⟨hz, hne⟩ := List.mem_filter.mp h
  have hn : name ≠ a := by simpa using hne
  simp [assignBinders, hz, Ne.symm hn]

theorem assignBinders_agree {next last : Nat} {h : Head} (hs : h.Scoped next last)
    (v : Nat → Bool) (focus : Option Nat) :
    ∀ a, a < next → assignBinders v h.binders focus a = v a := by
  intro a ha
  apply assignBinders_outside
  intro hm
  exact (Nat.not_le_of_gt ha) (hs.fresh a hm).1

end Hstar.GenericABind
