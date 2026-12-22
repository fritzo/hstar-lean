module

public import Hstar.A.Simple
import Mathlib.Data.List.Forall2
import Mathlib.Order.CompleteLattice.Basic

/-! A simpler recursive definition of A, seeded by the identity pair.

```text
A = Y λa. ⟨I, I⟩ ⊔ a (λr s. ⟨λu. r (u TOP) K ⊔ a (λr' s'. r (u (s' ⊥)) (K r')), λx y. s ⟨x, y⟩⟩)
```

It differs from `ASimple.term` only in the seed, which has no arity test.
After `n` widenings the section stores its payload and fields as one
nested pair, `s_n x y1 ... yn = ⟨...⟨⟨x,y1⟩,y2⟩...,yn⟩`, whose selector
receives the inner pair and the last field. The head replay rejects a
narrower section by the TOP fields of the decoder, and a wider one within
a factor of two by a field check whose discriminator decodes `K` to TOP. -/

@[expose] public section

namespace Hstar.ASimpleIdentity

open Observation (Behavior Completion Code)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open GenericABind
open ASimple (sectionStep sectionStep_apply nest nest_concat nest_peel kk ii pair_kk_app
  retractStepTerm retractStep_apply checkTerm check_apply widenTerm widen_apply widen_admissible
  fields_zero fields_succ)
open AConstructor (fields A_le_iSup_packed app_eq_bot_of_embed_le_A)

local infixl:75 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t
local notation "v0" => Expr.var 0

/-! ### The program -/

/-- `λa. ⟨I, I⟩ ⊔ a (widen a)`. -/
def operatorBody : Expr (Fin 1) :=
  tm[.j] @@ (tm[.pair] @@ tm[.identity] @@ tm[.identity]) @@ (v0 @@ (tm[widenTerm] @@ v0))

def operatorTerm : Term := operatorBody.bindAll

def operator : Behavior := Algebra.denote operatorTerm

theorem operator_apply (a : Behavior) :
    app operator a = Algebra.pair ii ii ⊔ app a (app (Algebra.denote widenTerm) a) := by
  have h := Expr.bindAll_apply operatorBody (Fin.cases a Fin.elim0)
  change app operator a = app (app (Algebra.denote .j) (Algebra.pair ii ii))
    (app a (app (Algebra.denote widenTerm) a)) at h
  rw [h, Behavior.j_apply]

/-- The identity-seeded recursive A, the least fixed point of `operator`. -/
def term : Term := .app .leastFixedPoint operatorTerm

theorem denote_term : (Algebra.denote term : Behavior) = fixed operator := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote operatorTerm) = _
  exact leastFixedPoint_apply _

/-! ### Nested sections -/

/-- `idSec 0 = I` and `idSec (n + 1) x y = idSec n ⟨x, y⟩`. -/
def idSec : Nat → Behavior
  | 0 => ii
  | n + 1 => app (Algebra.denote sectionStep) (idSec n)

theorem idSec_stack (n : Nat) (x : Behavior) (fs : List Behavior) (h : fs.length = n) :
    applyList (app (idSec n) x) fs = nest x fs := by
  induction n generalizing x fs with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    exact Observation.Behavior.identity_apply x
  | succ n ih =>
    cases fs with
    | nil => cases h
    | cons y ys =>
      change applyList (app (app (app (Algebra.denote sectionStep) (idSec n)) x) y) ys = _
      rw [sectionStep_apply, ih _ _ (Nat.succ.inj h)]
      rfl

/-- The selector of a section of width `n + 1` receives the inner pair and
the last field. -/
theorem idSec_select (n : Nat) (x : Behavior) (fs : List Behavior) (y k : Behavior)
    (tail : List Behavior) (h : fs.length = n) :
    applyList (app (idSec (n + 1)) x) (fs ++ y :: k :: tail) =
      applyList (app (app k (nest x fs)) y) tail := by
  rw [show fs ++ y :: k :: tail = (fs ++ [y]) ++ k :: tail by simp, applyList_append,
    idSec_stack (n + 1) x _ (by simp [h]), nest_concat]
  change applyList (app (Algebra.pair (nest x fs) y) k) tail = _
  rw [Behavior.pair_apply]

private theorem split_two {xs : List Behavior} {n : Nat} (h : n + 1 < xs.length) :
    xs = xs.take n ++ xs[n] :: xs[n + 1] :: xs.drop (n + 2) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

theorem idSec_apply_split {n : Nat} (x : Behavior) {xs : List Behavior} (h : n + 1 < xs.length) :
    applyList (app (idSec (n + 1)) x) xs =
      applyList (app (app xs[n + 1] (nest x (xs.take n))) xs[n]) (xs.drop (n + 2)) := by
  have hs := idSec_select n x (xs.take n) xs[n] xs[n + 1] (xs.drop (n + 2)) (by simp; omega)
  rw [← split_two h] at hs
  exact hs

/-! ### The packing -/

/-- Packing sections. Width zero uses `λx k. k x`; the replay uses only
positive widths. -/
def pSec : Nat → Behavior
  | 0 => continuation
  | n + 1 => idSec (n + 1)

def payload : Nat → List Behavior
  | 0 => [ii]
  | n + 1 => List.replicate (n + 1) kk

def fieldTail (n : Nat) (i : Fin n) (d : Behavior) : List Behavior :=
  List.replicate (n - 1 - i.val) kk ++ app kk d :: List.replicate i.val kk

def fieldPost (n : Nat) (i : Fin n) : List Behavior := List.replicate i.val kk

theorem pSec_top {n : Nat} (x : Behavior) {xs : List Behavior} (h : xs[n]? = some TOP) :
    applyList (app (pSec n) x) xs = TOP := by
  cases n with
  | zero => exact ASimple.sec_top 0 x xs h
  | succ n =>
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
    change applyList (app (idSec (n + 1)) x) xs = TOP
    rw [idSec_apply_split x hlt]
    simp only [he, top_apply, applyList_top]

theorem pSec_bot {n : Nat} (x : Behavior) {xs : List Behavior} (h : xs[n]? = some ⊥) :
    applyList (app (pSec n) x) xs = ⊥ := by
  cases n with
  | zero => exact ASimple.sec_bot 0 x xs h
  | succ n =>
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
    change applyList (app (idSec (n + 1)) x) xs = ⊥
    rw [idSec_apply_split x hlt]
    simp only [he, bot_apply, applyList_bot]

theorem pSec_payload {n : Nat} (x : Behavior) {fs : List Behavior} (h : fs.length = n) :
    applyList (app (pSec n) x) (fs ++ payload n) = x := by
  cases n with
  | zero => exact ASimple.sec_payload 0 x fs h
  | succ n =>
    rcases List.eq_nil_or_concat fs with h0 | ⟨gs, y, rfl⟩
    · subst h0
      cases h
    · rw [List.concat_eq_append] at h ⊢
      have hg : gs.length = n := by simpa using h
      change applyList (app (idSec (n + 1)) x) ((gs ++ [y]) ++ List.replicate (n + 1) kk) = x
      rw [List.replicate_succ, List.append_assoc, List.singleton_append,
        idSec_select n x gs y kk _ hg, k_apply, nest_peel x n gs (by omega), hg, Nat.sub_self,
        List.take_zero]
      rfl

theorem pSec_field {n : Nat} (i : Fin n) (d x : Behavior) {fs : List Behavior} {y : Behavior}
    (hlen : fs.length = n) (hy : fs[i.val]? = some y) :
    applyList (app (pSec n) x) (fs ++ fieldTail n i d) = applyList (app d y) (fieldPost n i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hi := i.isLt
    change applyList (app (idSec (n + 1)) x) (fs ++ fieldTail (n + 1) i d) = _
    rw [fieldTail, applyList_append, idSec_stack (n + 1) x fs hlen, applyList_append,
      nest_peel x _ fs (by omega)]
    have ht : fs.length - (n + 1 - 1 - i.val) = i.val + 1 := by omega
    rw [ht, List.take_add_one, hy, Option.toList_some, nest_concat, applyList, pair_kk_app]
    rfl

theorem fieldTail_mono (n : Nat) (i : Fin n) {d e : Behavior} (h : d ≤ e) :
    List.Forall₂ (· ≤ ·) (fieldTail n i d) (fieldTail n i e) := by
  have hr (l : List Behavior) : List.Forall₂ (· ≤ ·) l l :=
    List.forall₂_same.mpr (fun _ _ => le_rfl)
  exact List.rel_append (hr _) (.cons (app_mono le_rfl h) (hr _))

/-! ### Rejection by a decoding field check -/

/-- The decoder stack of width `m`. -/
def decStack (m : Nat) : Behavior := stackMap (List.replicate m TOP ++ payload m)

theorem decStack_kk {m : Nat} (hm : 0 < m) : app (decStack m) kk = TOP := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [decStack, stackMap_apply, List.replicate_succ, List.cons_append, applyList]
  obtain ⟨r0, rest, hr⟩ := List.exists_cons_of_ne_nil
    (show List.replicate m TOP ++ payload (m + 1) ≠ [] by simp [payload])
  rw [hr, applyList, k_apply, applyList_top]

theorem fields_length {n : Nat} (i : Fin n) (v : Behavior) : (fields i v).length = n := by
  simp [fields]

theorem fields_get {n : Nat} (i : Fin n) (v : Behavior) : (fields i v)[i.val]? = some v := by
  simp [fields]

theorem fields_take {n k : Nat} (i : Fin n) (v : Behavior) (hk : k ≤ i.val) :
    (fields i v).take k = List.replicate k TOP := by
  apply List.ext_getElem
  · simp [fields]
    omega
  · intro j h₁ h₂
    have hj : j < k := by simpa using h₂
    simp only [List.getElem_take, fields, List.getElem_ofFn, List.getElem_replicate]
    refine ite_eq_right_iff.mpr (fun he => absurd (congrArg Fin.val he) ?_)
    simp
    omega

/-- A field check at slot `i` whose discriminator is the decoder of width `m`. -/
def rejectStack (n : Nat) (i : Fin n) (m : Nat) : List Behavior :=
  fields i (app (pSec m) ⊥) ++ fieldTail n i (decStack m)

def RejectTest (n : Nat) (d : Behavior) : Prop :=
  ∃ (i : Fin n) (m : Nat), 0 < m ∧ d = stackMap (rejectStack n i m)

theorem rejectTest_safe {n : Nat} {d : Behavior} (h : RejectTest n d) (x : Behavior) :
    app d (app (pSec n) x) = ⊥ := by
  obtain ⟨i, m, _, rfl⟩ := h
  rw [stackMap_apply, rejectStack, pSec_field i _ x (fields_length i _) (fields_get i _), decStack,
    stackMap_apply, pSec_payload ⊥ (by simp), applyList_bot]

theorem pSec_reject {n k live : Nat} (hk : k < n) (hn : n < live) (hb : live + k + 1 < 2 * n) :
    ∃ (d : Behavior) (stack : List Behavior), RejectTest n d ∧ live < stack.length ∧
      stack.take k = List.replicate k TOP ∧ (∀ x, applyList x stack = TOP → app d x = TOP) ∧
      ∀ (w : Nat) (x : Behavior) (front : List Behavior) (j : Nat), j < live →
        front.length + (live - j) = w → applyList (app (pSec w) x) (front ++ stack.drop j) = TOP := by
  let i : Fin n := ⟨2 * n - 1 - live, by omega⟩
  let P := fields i (app (pSec n) ⊥) ++ List.replicate (n - 2 - i.val) kk
  let Kd := app kk (decStack n)
  let Q := List.replicate i.val kk
  have hstack : rejectStack n i n = P ++ kk :: Kd :: Q := by
    simp only [rejectStack, fieldTail, P, Kd, Q, List.append_assoc]
    congr 1
    rw [show n - 1 - i.val = (n - 2 - i.val) + 1 by simp [i]; omega, List.replicate_succ',
      List.append_assoc, List.singleton_append]
  have hP : P.length = live - 1 := by
    simp [P, fields_length, i]
    omega
  refine ⟨stackMap (rejectStack n i n), rejectStack n i n, ⟨i, n, by omega, rfl⟩, ?_, ?_,
    fun x hx => by rw [stackMap_apply]; exact hx, ?_⟩
  · rw [hstack]
    simp [hP]
    omega
  · rw [rejectStack, List.take_append_of_le_length (by rw [fields_length]; omega),
      fields_take i _ (by simp [i]; omega)]
  · intro w x front j hj hw
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    rw [hstack, List.drop_append_of_le_length (by omega), ← List.append_assoc]
    change applyList (app (idSec (w' + 1)) x) _ = _
    rw [idSec_select w' x _ kk Kd Q (by simp; omega)]
    simp only [Kd, k_apply, decStack_kk (show 0 < n by omega), applyList_top]

/-- The identity-seeded sections as a packing. It is not a global instance. -/
@[reducible] def packing : Packing where
  sec := pSec
  payload := payload
  fieldTail := fieldTail
  fieldPost := fieldPost
  sec_top x _ h := pSec_top x h
  sec_bot x _ h := pSec_bot x h
  sec_payload x _ h := pSec_payload x h
  sec_field i d x _ _ hlen hy := pSec_field i d x hlen hy
  fieldTail_mono i _ _ h := fieldTail_mono _ i h
  RejectTest := RejectTest
  rejectTest_safe h x := rejectTest_safe h x
  rejectTest_preservesJoin h := by
    obtain ⟨_, _, _, rfl⟩ := h
    exact stackMap_preservesJoin _
  reject hk hn hb := pSec_reject hk hn hb

/-! ### Retractions of each width -/

/-- The retraction paired with `idSec n`, built from a fixed `a`. -/
def retract (a : Behavior) : Nat → Behavior
  | 0 => ii
  | n + 1 => app (app (Algebra.denote retractStepTerm) a) (retract a n)

theorem retract_succ_apply (a : Behavior) (n : Nat) (u : Behavior) :
    app (retract a (n + 1)) u = app (app (retract a n) (app u TOP)) kk ⊔
      app a (app (app (Algebra.denote checkTerm) (retract a n)) u) :=
  retractStep_apply _ _ _

theorem fieldTail_succ (n : Nat) (j : Fin n) (d : Behavior) :
    fieldTail (n + 1) j.succ d = fieldTail n j d ++ [kk] := by
  have hj := j.isLt
  simp only [fieldTail, Fin.val_succ, List.cons_append, List.append_assoc, List.replicate_succ']
  congr 2
  omega

section bounds

variable {a : Behavior}

/-- The decoder reads the payload with TOP in every field. -/
theorem decode_le (n : Nat) (u : Behavior) :
    applyList u (List.replicate n TOP ++ List.replicate n kk) ≤ app (retract a n) u := by
  induction n generalizing u with
  | zero =>
    change u ≤ app ii u
    rw [Observation.Behavior.identity_apply]
  | succ n ih =>
    rw [retract_succ_apply]
    refine le_trans (le_of_eq ?_) (le_sup_of_le_left (app_mono (ih (app u TOP)) le_rfl))
    rw [List.replicate_succ, List.replicate_succ', List.cons_append, applyList, ← applyList_snoc,
      List.append_assoc]

theorem decStack_le {m : Nat} (hm : 0 < m) : decStack m ≤ retract a m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  apply Algebra.le_of_app_le
  intro u
  change app (stackMap (List.replicate (m + 1) TOP ++ List.replicate (m + 1) kk)) u ≤ _
  rw [stackMap_apply]
  exact decode_le (m + 1) u

/-- Each field is checked by every positive-width pair of `a`. -/
theorem field_le (hpair : ∀ m, 0 < m → Algebra.pair (retract a m) (pSec m) ≤ a)
    {m : Nat} (hm : 0 < m) :
    ∀ (n : Nat) (i : Fin n) (u : Behavior),
      applyList u (fields i (app (pSec m) ⊥) ++ fieldTail n i (retract a m)) ≤
        app (retract a n) u := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i u
    rw [retract_succ_apply]
    cases i using Fin.cases with
    | zero =>
      refine le_sup_of_le_right ?_
      have hp := app_mono (hpair m hm)
        (le_rfl : app (app (Algebra.denote checkTerm) (retract a n)) u ≤ _)
      rw [Behavior.pair_apply, check_apply] at hp
      refine le_trans ?_ hp
      refine le_trans (le_of_eq ?_) (app_mono (decode_le n (app u (app (pSec m) ⊥))) le_rfl)
      rw [fields_zero, List.cons_append, applyList, ← applyList_snoc]
      simp only [fieldTail, Fin.val_zero, List.replicate_zero, List.append_assoc,
        Nat.sub_zero, Nat.add_sub_cancel]
    | succ j =>
      refine le_sup_of_le_left ?_
      refine le_trans (le_of_eq ?_) (app_mono (ih j (app u TOP)) le_rfl)
      rw [fields_succ, fieldTail_succ, List.cons_append, applyList, ← applyList_snoc,
        List.append_assoc]

end bounds

/-! ### Soundness -/

theorem base_admissible : Algebra.Admissible ii ii := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app ii (app ii x) ≤ x
  rw [Observation.Behavior.identity_apply, Observation.Behavior.identity_apply]

theorem embed_operator_le_A {b : Behavior} (hb : Completion.embed b ≤ Completion.A) :
    Completion.embed (app operator b) ≤ Completion.A := by
  rw [operator_apply, Completion.embed_sup]
  refine sup_le (Completion.embed_pair_le_A base_admissible) ?_
  intro args hargs
  obtain ⟨c, hc⟩ : ∃ c : Code, ofCode c = app (Algebra.denote widenTerm) b := by
    obtain ⟨t, ht⟩ := exists_term (app (Algebra.denote widenTerm) b)
    exact ⟨_, (Behavior.denote_eq t).symm.trans ht⟩
  have hb' : (c :: args) ∈ b.traces := by
    apply (trace_iff_applyList_ne_bot _ _).mpr
    have h := (trace_iff_applyList_ne_bot _ _).mp hargs
    simpa only [List.map_cons, applyList, hc] using h
  obtain ⟨r, s, hrs, hpair⟩ := (Completion.mem_A _).mp (hb hb')
  apply (Completion.mem_A _).mpr
  refine ⟨_, _, widen_admissible hb hrs, ?_⟩
  apply (trace_iff_applyList_ne_bot _ _).mpr
  have h := (trace_iff_applyList_ne_bot _ _).mp hpair
  simpa only [List.map_cons, applyList, hc, Behavior.pair_apply, widen_apply] using h

theorem embed_fixed_le_A : Completion.embed (fixed operator) ≤ Completion.A := by
  apply (Completion.embed_fixed_le_iff _ _).mpr
  intro k
  induction k with
  | zero => exact Completion.embed_bot_le _
  | succ k ih => exact embed_operator_le_A ih

/-! ### Completeness -/

theorem pair_le_fixed (n : Nat) :
    Algebra.pair (retract (fixed operator) n) (idSec n) ≤ fixed operator := by
  induction n with
  | zero =>
    rw [fixed_unfold operator, operator_apply]
    exact le_sup_left
  | succ n ih =>
    conv_rhs => rw [fixed_unfold operator, operator_apply]
    refine le_sup_of_le_right ?_
    refine le_trans (le_of_eq ?_) (app_mono ih le_rfl)
    rw [Behavior.pair_apply, widen_apply]
    rfl

theorem pSec_pair_le_fixed (n : Nat) (hn : 0 < n) :
    Algebra.pair (retract (fixed operator) n) (pSec n) ≤ fixed operator := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact pair_le_fixed (n + 1)

attribute [local instance] packing in
theorem planned_retraction_le {a : Behavior}
    (hpair : ∀ m, 0 < m → Algebra.pair (retract a m) (pSec m) ≤ a)
    (n : Nat) (tests : List Behavior) (hn : 0 < n) (hs : ∀ d ∈ tests, PlannedTest n d) :
    Packing.retraction n tests ≤ retract a n := by
  refine AConstructor.planned_retraction_le (retract a) ?_ ?_ ?_ n tests hn hs
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    apply Algebra.le_of_app_le
    intro u
    change app (Packing.decode (n + 1)) u ≤ app (retract _ (n + 1)) u
    rw [Packing.decode_apply]
    exact decode_le (n + 1) u
  · rintro n d _ ⟨i, m, hm, rfl⟩
    apply Algebra.le_of_app_le
    intro u
    change app (stackMap (rejectStack n i m)) u ≤ app (retract _ n) u
    rw [stackMap_apply]
    refine le_trans (applyList_mono₂ le_rfl
      (List.rel_append (List.forall₂_same.mpr (fun _ _ => le_rfl)) (fieldTail_mono n i (decStack_le hm))))
      (field_le hpair hm n i u)
  · intro n m i hm
    apply Algebra.le_of_app_le
    intro u
    change app (stackMap _) u ≤ app (retract _ n) u
    rw [stackMap_apply]
    exact field_le hpair hm n i u

attribute [local instance] packing in
/-- Completeness in positive-width basis form. -/
theorem A_le_iSup_pos_widths {a : Behavior}
    (hpair : ∀ m, 0 < m → Algebra.pair (retract a m) (pSec m) ≤ a) :
    Completion.A ≤ ⨆ n : {n : Nat // 0 < n},
      Completion.embed (Algebra.pair (retract a n.1) (idSec n.1)) := by
  refine le_trans (AConstructor.A_le_iSup_of_plans (retract a) (planned_retraction_le hpair)) ?_
  · refine iSup_le fun ⟨n, hn⟩ => ?_
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact le_iSup (fun n : {n : Nat // 0 < n} =>
      Completion.embed (Algebra.pair (retract a n.1) (idSec n.1))) ⟨n + 1, Nat.succ_pos n⟩

/-- Completeness in basis form: A lies below the join of the width
instances of any `a` containing its own positive-width pairs. -/
theorem A_le_iSup_widths {a : Behavior}
    (hpair : ∀ m, 0 < m → Algebra.pair (retract a m) (pSec m) ≤ a) :
    Completion.A ≤ ⨆ n, Completion.embed (Algebra.pair (retract a n) (idSec n)) := by
  refine (A_le_iSup_pos_widths hpair).trans (iSup_le fun ⟨n, hn⟩ => ?_)
  exact le_iSup (fun n => Completion.embed (Algebra.pair (retract a n) (idSec n))) n

theorem A_le_embed_fixed : Completion.A ≤ Completion.embed (fixed operator) :=
  (A_le_iSup_widths pSec_pair_le_fixed).trans
    (iSup_le fun n => (Completion.embed_le_iff _ _).mpr (pair_le_fixed n))

/-- The identity-seeded recursive term denotes the specified completed
supremum. -/
theorem term_eq_A : Completion.embed (Algebra.denote term) = Completion.A := by
  rw [denote_term]
  exact le_antisymm embed_fixed_le_A A_le_embed_fixed

/-- Basis: A is the join of one explicit admissible pair per width,
widened `n` times from the identity pair with `a := A`. -/
theorem A_eq_iSup_widths : Completion.A =
    ⨆ n, Completion.embed (Algebra.pair (retract (fixed operator) n) (idSec n)) := by
  apply le_antisymm (A_le_iSup_widths pSec_pair_le_fixed)
  refine iSup_le fun n => ?_
  rw [← embed_fixed_le_A.antisymm A_le_embed_fixed]
  exact (Completion.embed_le_iff _ _).mpr (pair_le_fixed n)

end Hstar.ASimpleIdentity
