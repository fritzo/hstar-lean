module

public import Hstar.GenericABindFieldModel
import Hstar.BohmStrictness

/-! Select an arity clock or one forwarding field from a head observation. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

variable [Packing]

local notation "TOP" => (Top.top : Behavior)

def Label.atom : Label → Atom
  | .sec a => .sec a
  | .rigid a => .rigid a

def Label.payloadArity : Label → Nat
  | .sec _ => 1
  | .rigid _ => 0

omit [Packing] in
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
      apply Packing.sec_top
      simpa only [Label.payloadArity, List.getElem?_cons_succ] using hx
  | rigid a =>
    by_cases ha : v a = true
    · simp only [Label.atom, atomValue, rigidValue, ha, ite_true]
      exact Packing.sec_top _ (by simpa only [Label.payloadArity, Nat.add_zero] using hx)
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

omit [Packing] in
theorem completeFields_length {n : Nat} {front : List Behavior} (h : front.length ≤ n) :
    (completeFields n front).length = n := by
  simp [completeFields, Nat.add_sub_of_le h]

omit [Packing] in
theorem completeFields_slot (n : Nat) (front : List Behavior) {i : Nat} {x : Behavior}
    (h : front[i]? = some x) : (completeFields n front)[i]? = some x := by
  rw [completeFields, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

def fieldProbe (n : Nat) (i : Fin n) (d : Behavior) (initial : List Behavior) : List Behavior :=
  completeFields n initial ++ Packing.fieldTail n i d

theorem fieldProbe_append_drop (n : Nat) (i : Fin n) (d : Behavior)
    (initial front : List Behavior) (hlen : front.length = initial.length) :
    front ++ (fieldProbe n i d initial).drop initial.length = fieldProbe n i d front := by
  simp [fieldProbe, completeFields, List.append_assoc, hlen]

theorem fieldProbe_apply (n : Nat) (i : Fin n) (d x : Behavior) (front : List Behavior)
    (hlen : front.length ≤ n) (y : Behavior) (hy : front[i.val]? = some y) :
    applyList (app (Packing.sec n) x) (fieldProbe n i d front) =
      applyList (app d y) (Packing.fieldPost n i) := by
  rw [fieldProbe]
  exact Packing.sec_field i d x (completeFields_length hlen)
    (completeFields_slot n front hy)

theorem fieldProbe_kills (n : Nat) (i : Fin n) (d : Behavior) (initial : List Behavior)
    (hlen : initial.length ≤ n) (y : Behavior) (hy : initial[i.val]? = some y)
    (hz : app d y = ⊥) : Packing.SafeTest n (stackMap (fieldProbe n i d initial)) := by
  intro x
  rw [stackMap_apply, fieldProbe_apply n i d x initial hlen y hy, hz, applyList_bot]

/-- Finite syntax of the tests used in head replay. The recursive case
uses the same inner pair for the selected field and its discriminator. -/
inductive PlannedTest : Nat → Behavior → Prop where
  | reject {n : Nat} {d : Behavior} (hn : 0 < n) (h : Packing.RejectTest n d) : PlannedTest n d
  | field {n m : Nat} (i : Fin n) {d : Behavior} {initial : List Behavior}
      (hlen : initial.length ≤ n) (hm : 0 < m)
      (hs : initial[i.val]? = some (app (Packing.sec m) ⊥)) (hd : PlannedTest m d) :
      PlannedTest n (stackMap (fieldProbe n i d initial))
  /-- A field test whose discriminator is the inner decoder. -/
  | fieldDecode {n m : Nat} (i : Fin n) {initial : List Behavior}
      (hlen : initial.length ≤ n) (hm : 0 < m)
      (hs : initial[i.val]? = some (app (Packing.sec m) ⊥)) :
      PlannedTest n (stackMap (fieldProbe n i (Packing.decode m) initial))

theorem PlannedTest.safe {n : Nat} {d : Behavior} (h : PlannedTest n d) : Packing.SafeTest n d := by
  induction h with
  | reject _ h => exact Packing.rejectTest_safe h
  | field i hlen _ hs hd ih =>
    exact fieldProbe_kills _ i _ _ hlen _ hs (ih ⊥)
  | fieldDecode i hlen _ hs =>
    exact fieldProbe_kills _ i _ _ hlen _ hs (Packing.decode_section _ ⊥)

theorem PlannedTest.preservesJoin {n : Nat} {d : Behavior} (h : PlannedTest n d) :
    PreservesJoin d := by
  cases h with
  | reject _ h => exact Packing.rejectTest_preservesJoin h
  | field => exact stackMap_preservesJoin _
  | fieldDecode => exact stackMap_preservesJoin _

/-- A field discriminator: the decoder or a planned test. Both kill the
unmodified marker of their width. -/
def Discriminator (n : Nat) (d : Behavior) : Prop := d = Packing.decode n ∨ PlannedTest n d

theorem Discriminator.kills {n : Nat} {d : Behavior} (h : Discriminator n d) :
    app d (app (Packing.sec n) ⊥) = ⊥ := by
  rcases h with rfl | h
  · exact Packing.decode_section n ⊥
  · exact h.safe ⊥

theorem PlannedTest.ofDiscriminator {n m : Nat} (i : Fin n) {d : Behavior} {initial : List Behavior}
    (hlen : initial.length ≤ n) (hm : 0 < m) (hs : initial[i.val]? = some (app (Packing.sec m) ⊥))
    (hd : Discriminator m d) : PlannedTest n (stackMap (fieldProbe n i d initial)) := by
  rcases hd with rfl | hd
  · exact .fieldDecode i hlen hm hs
  · exact .field i hlen hm hs hd

private theorem marker_reject (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool)
    (tag : Label) {k live : Nat} {stack : List Behavior}
    (hlen : live < stack.length) (hkl : k < live)
    (hsec : ∀ (w : Nat) (x : Behavior) (front : List Behavior) (j : Nat), j < live →
      front.length + (live - j) = w → applyList (app (Packing.sec w) x) (front ++ stack.drop j) = TOP)
    (front : List Behavior) (hf : front.length + (live - k) = tag.width budget + tag.payloadArity) :
    applyList (atomValue budget r v tag.atom) (front ++ stack.drop k) = TOP := by
  cases tag with
  | sec a =>
    cases front with
    | cons x fr =>
      change applyList (app (Packing.sec ((Label.sec a).width budget)) x) (fr ++ stack.drop k) = TOP
      exact hsec _ x fr k hkl (by simp [Label.payloadArity] at hf; omega)
    | nil =>
      have hw := (Label.sec a).width_gt budget
      have hf' : live - k = (Label.sec a).width budget + 1 := by simpa [Label.payloadArity] using hf
      have hk : k < stack.length := by omega
      rw [List.nil_append, List.drop_eq_getElem_cons hk]
      change applyList (app (Packing.sec ((Label.sec a).width budget)) stack[k]) (stack.drop (k + 1)) = TOP
      simpa using hsec _ stack[k] [] (k + 1) (by omega) (by simp; omega)
  | rigid a =>
    by_cases hv : v a = true
    · simp only [Label.atom, atomValue, rigidValue, hv, ite_true]
      exact hsec _ ⊥ front k hkl (by simpa [Label.payloadArity] using hf)
    · simp [Label.atom, atomValue, rigidValue, hv, applyList_top]

private theorem label_mismatch (budget : Nat) (target tag : Label) (h : Head)
    (htag : h.atom = some tag.atom)
    (hb : h.binders.length ≤ budget) (ha : h.args.length ≤ budget) (hmis : ¬ h.aligned target)
    (hidx : tag.index ≤ budget) :
    ∃ (d : Behavior) (probe : List Behavior), Discriminator (target.width budget) d ∧
      probe.take h.binders.length = List.replicate h.binders.length TOP ∧
      (∀ x, applyList x probe = TOP → app d x = TOP) ∧
      ∀ (r : Nat → Behavior) (v : Nat → Bool) (front : List Behavior), front.length = h.args.length →
        applyList (atomValue budget r v tag.atom) (front ++ probe.drop h.binders.length) = TOP := by
  let n := target.width budget
  let k := h.binders.length
  let m := h.args.length
  have hw := target.width_gt budget
  have hraw := tag.width_gt budget
  have hpa := tag.payloadArity_le
  let live := k + (tag.width budget + tag.payloadArity - m)
  have hm : tag ≠ target ∨ m ≠ k + target.payloadArity := by
    by_cases hh : tag = target
    · refine Or.inr (fun hlen => hmis ⟨htag.trans ?_, hlen⟩)
      rw [hh]
    · exact Or.inl hh
  have hne : live ≠ n := by
    intro hl
    have hshift : tag.width budget + (tag.payloadArity + k) = target.width budget + m := by
      dsimp [live, n] at hl
      omega
    by_cases ht : tag = target
    · subst ht
      rcases hm with hh | hh
      · exact hh rfl
      · exact hh (by omega)
    · exact Label.width_separated ht (by omega) (by omega) hshift
  by_cases hlt : live < n
  · let dec := List.replicate n TOP ++ Packing.payload n
    refine ⟨Packing.decode n, dec, Or.inl rfl, ?_, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp [n]; omega)]
      simp
      omega
    · intro x hx
      rw [Packing.decode_apply]
      exact hx
    · intro r v front hf
      apply marker_top
      rw [List.getElem?_append_right (by omega), List.getElem?_drop, hf,
        show k + (tag.width budget + tag.payloadArity - h.args.length) = live from rfl,
        List.getElem?_append_left (by simpa using hlt)]
      simp [hlt]
  · have hband := Label.width_band (budget := budget) tag target hidx
    obtain ⟨d, stack, hrej, hlen, htake, hdtop, hsec⟩ :=
      Packing.reject (n := n) (k := k) (live := live) (by dsimp [n, k]; omega) (by omega)
        (by dsimp [live, n, k, m]; omega)
    refine ⟨d, stack, Or.inr (.reject (by omega) hrej), htake, hdtop, ?_⟩
    intro r v front hf
    exact marker_reject budget r v tag hlen (by dsimp [live, k, m]; omega) hsec front
      (by dsimp [live, k, m]; omega)

/-- Mismatches are rejected using the decoder or the packing's rejection
test: the decoder sends narrower selectors and TOP heads to TOP, and the
rejection stack handles wider selectors within the factor-two band of
label widths. -/
theorem mismatch_reject (budget : Nat) (target : Label) (h : Head)
    (hb : h.binders.length ≤ budget) (ha : h.args.length ≤ budget) (hmis : ¬ h.aligned target)
    (hbare : ∀ a, h.atom = some (.retract a) → h.args = [])
    (hidx : ∀ l : Label, h.atom = some l.atom → l.index ≤ budget) :
    ∃ (d : Behavior) (probe : List Behavior), Discriminator (target.width budget) d ∧
      probe.take h.binders.length = List.replicate h.binders.length TOP ∧
      (∀ x, applyList x probe = TOP → app d x = TOP) ∧
      ∀ (ts : Tests) (r : Nat → Behavior) (v : Nat → Bool) (front : List Behavior),
        ts.Fits budget r → front.length = h.args.length →
        applyList (headValue budget r v h.atom) (front ++ probe.drop h.binders.length) = TOP := by
  let n := target.width budget
  let k := h.binders.length
  have hw := target.width_gt budget
  let dec := List.replicate n TOP ++ Packing.payload n
  have hdecTake : dec.take k = List.replicate k TOP := by
    rw [List.take_append_of_le_length (by simp [n, k]; omega)]
    simp
    omega
  have hdecTop : ∀ x, applyList x dec = TOP → app (Packing.decode n) x = TOP := by
    intro x hx
    rw [Packing.decode_apply]
    exact hx
  cases he : h.atom with
  | none =>
    refine ⟨_, dec, Or.inl rfl, hdecTake, hdecTop, fun _ _ _ _ _ _ => ?_⟩
    simp [headValue, applyList_top]
  | some atom =>
    cases atom with
    | retract a =>
      have hnil := hbare a he
      refine ⟨_, dec, Or.inl rfl, hdecTake, hdecTop, ?_⟩
      intro ts r v front hfit hf
      have hz : front = [] := List.length_eq_zero_iff.mp (by simp [hf, hnil])
      have hk : k < dec.length := by simp [dec, n, k]; omega
      have he' : dec[k] = TOP := by
        rw [List.getElem_append_left (by simp [n, k]; omega)]
        simp
      rw [hz, List.nil_append, List.drop_eq_getElem_cons hk]
      change applyList (app (r a) dec[k]) _ = _
      rw [he', hfit.top a, applyList_top]
    | sec a =>
      obtain ⟨d, probe, hd, hp, hdt, ht⟩ := label_mismatch budget target (.sec a) h he hb ha hmis
        (hidx (.sec a) he)
      exact ⟨d, probe, hd, hp, hdt, fun _ r v front _ hf => ht r v front hf⟩
    | rigid a =>
      obtain ⟨d, probe, hd, hp, hdt, ht⟩ := label_mismatch budget target (.rigid a) h he hb ha hmis
        (hidx (.rigid a) he)
      exact ⟨d, probe, hd, hp, hdt, fun _ r v front _ hf => ht r v front hf⟩

def Tests.Planned (budget : Nat) (ts : Tests) : Prop :=
  ∀ t ∈ ts, PlannedTest ((Label.sec t.1).width budget) t.2

theorem Tests.Planned.safe {budget : Nat} {ts : Tests} (hs : ts.Planned budget) : ts.Safe budget :=
  fun t ht => ⟨(hs t ht).safe, (hs t ht).preservesJoin⟩

theorem Tests.Planned.append {budget : Nat} {ts us : Tests}
    (ht : ts.Planned budget) (hu : us.Planned budget) : (ts ++ us).Planned budget := by
  intro t h
  rcases List.mem_append.mp h with h | h
  · exact ht t h
  · exact hu t h

theorem Tests.Planned.cons {budget a : Nat} {d : Behavior} {ts : Tests}
    (hd : PlannedTest ((Label.sec a).width budget) d) (ht : ts.Planned budget) :
    Tests.Planned budget ((a, d) :: ts) := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h
  · exact hd
  · exact ht _ h

theorem assignBinders_slot (budget : Nat) (v : Nat → Bool) (zs : List Nat) (i a : Nat)
    (ha : zs[i]? = some a) :
    (zs.map (rigidValue budget (assignBinders v zs (some a))))[i]? =
      some (app (Packing.sec ((Label.rigid a).width budget)) ⊥) := by
  rw [List.getElem?_map, ha]
  simp [rigidValue, assignBinders_focus (List.mem_of_getElem? ha)]

omit [Packing] in
theorem assignBinders_round_inert (v : Nat → Bool) (zs : List Nat) (a : Nat) :
    ∀ name ∈ zs.filter (· != a), assignBinders v zs (some a) name = false := by
  intro name h
  obtain ⟨hz, hne⟩ := List.mem_filter.mp h
  have hn : name ≠ a := by simpa using hne
  simp [assignBinders, hz, Ne.symm hn]

omit [Packing] in
theorem assignBinders_agree {next last : Nat} {h : Head} (hs : h.Live next last)
    (v : Nat → Bool) (focus : Option Nat) :
    ∀ a, a < next → assignBinders v h.binders focus a = v a := by
  intro a ha
  apply assignBinders_outside
  intro hm
  exact (Nat.not_le_of_gt ha) (hs.fresh a hm).1

end Hstar.GenericABind
