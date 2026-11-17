module

public import Hstar.AConstructorProbes
import Hstar.BohmStrictness
import Mathlib.Data.List.OfFn

/-! The finite recursive program for the completed admissible-pair supremum. -/

@[expose] public section

set_option maxRecDepth 5000

namespace Hstar.AConstructor

open Observation (Behavior Completion)
open Observation.Behavior
open ABindFieldBoxes
open GenericABind (pack_stack fieldSelectorAt fieldSelectorAt_apply)

local infixl:75 " @@ " => Expr.app
local notation "tm[" t "]" => Expr.const t
local notation "v0" => Expr.var 0
local notation "v1" => Expr.var 1
local notation "v2" => Expr.var 2
local notation "v3" => Expr.var 3
local notation "v4" => Expr.var 4
local notation "v5" => Expr.var 5
local notation "v6" => Expr.var 6

def topStack (n : Nat) : Behavior := stackMap (List.replicate n ⊤)

theorem topStack_succ (n : Nat) :
    topStack (n + 1) = Algebra.comp (topStack n) (evalAt ⊤) := rfl

theorem topStack_apply (n : Nat) (x : Behavior) :
    app (topStack n) x = applyList x (List.replicate n ⊤) :=
  stackMap_apply _ _

def ignore (n : Nat) : Behavior := Algebra.denote (Polynomial.constantTerm n)

theorem ignore_succ (n : Nat) : ignore (n + 1) = Algebra.comp (Algebra.denote .k) (ignore n) :=
  rfl

theorem postOperator_succ (n : Nat) :
    postOperator (n + 1) = Algebra.comp (Algebra.denote .b) (postOperator n) := rfl

private theorem eq_of_stack (n : Nat) (f g : Behavior)
    (h : ∀ xs : List Behavior, xs.length = n → applyList f xs = applyList g xs) : f = g := by
  apply le_antisymm <;> apply le_of_applyList_fin n <;> intro env
  · exact (h _ (by simp)).le
  · exact (h _ (by simp)).ge

theorem pack_zero : pack 0 = continuation := by
  apply ext
  intro x
  apply ext
  intro k
  have h := pack_stack 0 x k [] [] rfl
  rw [continuation_apply]
  exact h

/-- Turn a selector for a packed pair into a selector for its two payloads. -/
def unpackSelectorBody : Expr (Fin 2) := v1 @@ (tm[.continuation] @@ v0)

def unpackSelector : Term := unpackSelectorBody.bindAll

def packStepBody : Expr (Fin 4) :=
  v3 @@ tm[unpackSelector] @@ (v2 @@ (tm[.pair] @@ v1 @@ v0))

def packStep : Term := packStepBody.bindAll

theorem packStep_apply (p s x a : Behavior) :
    app (app (app (app (Algebra.denote packStep) p) s) x) a =
      app (app p (Algebra.denote unpackSelector)) (app s (Algebra.pair x a)) := by
  have h := Expr.bindAll_apply packStepBody
    (Fin.cases a (Fin.cases x (Fin.cases s (Fin.cases p Fin.elim0))))
  exact h

theorem unpackSelector_apply (q k : Behavior) :
    app (app (Algebra.denote unpackSelector) q) k = app q (app continuation k) := by
  have h := Expr.bindAll_apply unpackSelectorBody (Fin.cases k (Fin.cases q Fin.elim0))
  exact h

theorem pack_succ (n : Nat) :
    pack (n + 1) = app (app (Algebra.denote packStep) (postOperator n)) (pack n) := by
  apply ext
  intro x
  apply ext
  intro a
  apply eq_of_stack (n + 1)
  intro xs hxs
  have hn : (xs.take n).length = n := by simp [hxs]
  obtain ⟨k, hk⟩ : ∃ k, xs.drop n = [k] := by
    apply List.length_eq_one_iff.mp
    simp [hxs]
  have he := List.take_append_drop n xs
  rw [hk] at he
  nth_rw 2 [← he]
  rw [packStep_apply, postOperator_apply, applyList_append, Polynomial.post_apply _ _ _ _ hn, applyList,
    unpackSelector_apply]
  have h := pack_stack n (Algebra.pair x a) (app continuation k) (xs.take n) [] hn
  change applyList (app (pack n) (Algebra.pair x a)) (xs.take n ++ [app continuation k]) =
    applyList (app (app continuation k) (Algebra.pair x a)) (xs.take n) at h
  rw [applyList_append] at h
  rw [show app (applyList (app (pack n) (Algebra.pair x a)) (xs.take n)) (app continuation k) =
      applyList (app (app continuation k) (Algebra.pair x a)) (xs.take n) from h,
    continuation_apply, Behavior.pair_apply]
  have hl := pack_stack (n + 1) x k (a :: xs.take n) [] (by simp [hn])
  change applyList (app (pack (n + 1)) x) (a :: (xs.take n ++ [k])) =
    applyList (app (app k x) a) (xs.take n) at hl
  simpa only [applyList, he] using hl

theorem payloadSelector_eq (n : Nat) : payloadSelector n = ignore n := by
  apply ext
  intro x
  apply eq_of_stack n
  intro xs hxs
  obtain ⟨env, rfl⟩ := ReadbackScope.exists_reverse_ofFn xs hxs
  rw [payloadSelector_apply, ignore, Polynomial.constantTerm_apply]
  simpa only [List.append_nil, applyList] using
    (Polynomial.apply_constant_prefix n x ((List.ofFn env).reverse) [] (by simp)).symm

/-- Insert a discarded argument just after the selector's payload. -/
def skipField (k : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (Algebra.denote .k)) k

theorem skipField_apply (k x a : Behavior) : app (app (skipField k) x) a = app k x := by
  change app (app (Algebra.comp (Algebra.denote .k) k) x) a = _
  rw [Behavior.comp_apply, Behavior.k_apply]

def shiftSelectorBody : Expr (Fin 2) := v1 @@ (tm[.b] @@ tm[.k] @@ v0)

def shiftSelector : Term := shiftSelectorBody.bindAll

theorem shiftSelector_apply (q k : Behavior) :
    app (app (Algebra.denote shiftSelector) q) k = app q (skipField k) := by
  have h := Expr.bindAll_apply shiftSelectorBody (Fin.cases k (Fin.cases q Fin.elim0))
  exact h

def shift (n : Nat) : Behavior :=
  Algebra.comp (app (postOperator n) (Algebra.denote shiftSelector)) (evalAt ⊤)

theorem shift_apply (n : Nat) (x k : Behavior) (xs : List Behavior) (hlen : xs.length = n) :
    app (applyList (app (shift n) x) xs) k =
      app (applyList (app x ⊤) xs) (skipField k) := by
  rw [shift, Behavior.comp_apply, evalAt_apply, postOperator_apply,
    Polynomial.post_apply _ _ _ _ hlen, shiftSelector_apply]

theorem project_succ (n : Nat) (i : Fin n) (r : Behavior) :
    fieldSelectorAt (n + 1) i.succ r = skipField (fieldSelectorAt n i r) := by
  apply ext
  intro x
  apply ext
  intro a
  apply eq_of_stack n
  intro xs hxs
  rw [skipField_apply]
  have hi : i.val < xs.length := by omega
  have hs : xs[i.val]? = some xs[i.val] := List.getElem?_eq_getElem hi
  change applyList (app (fieldSelectorAt (n + 1) i.succ r) x) (a :: xs) = _
  rw [fieldSelectorAt_apply _ _ _ _ _ (by simp [hxs]) _ (show (a :: xs)[i.succ.val]? = _ from hs),
    fieldSelectorAt_apply _ _ _ _ _ hxs _ hs]

theorem forwardTest_succ (a : Behavior) (n : Nat) (i : Fin n) :
    forwardTest a (n + 1) i.succ = Algebra.comp (forwardTest a n i) (shift n) := by
  apply ext
  intro x
  rw [Behavior.comp_apply, forwardTest, forwardTest, forward_apply, forward_apply]
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  rw [callback_apply, callback_apply, feed_apply, feed_apply, project_apply, project_apply, project_succ]
  rw [shift_apply _ _ _ _ (by simp [fields])]
  have h : fields i.succ (app s ⊥) = ⊤ :: fields i (app s ⊥) := by
    simp [fields, List.ofFn_succ, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero i)]
  rw [h, applyList]

def firstProject (n : Nat) : Behavior :=
  Algebra.comp (Algebra.denote .k) (app (Algebra.denote .b) (ignore n))

theorem project_zero (n : Nat) (r : Behavior) :
    fieldSelectorAt (n + 1) 0 r = app (firstProject n) r := by
  apply ext
  intro x
  apply ext
  intro w
  apply eq_of_stack n
  intro xs hxs
  rw [firstProject, Behavior.comp_apply, Behavior.k_apply]
  change _ = applyList (app (Algebra.comp (ignore n) r) w) xs
  rw [Behavior.comp_apply, ignore, Polynomial.constantTerm_apply]
  change applyList (app (fieldSelectorAt (n + 1) 0 r) x) (w :: xs) = _
  rw [fieldSelectorAt_apply _ _ _ _ _ (by simp [hxs]) w rfl]
  simpa only [List.append_nil, applyList] using
    (Polynomial.apply_constant_prefix n (app r w) xs [] hxs).symm

theorem forwardTest_zero (a : Behavior) (n : Nat) :
    forwardTest a (n + 1) 0 = forward a (app (Algebra.denote .b) (topStack n)) (firstProject n) := by
  apply ext
  intro x
  rw [forwardTest, forward_apply, forward_apply]
  congr 1
  apply ext
  intro r
  apply ext
  intro s
  rw [callback_apply, callback_apply, feed_apply, project_apply, project_zero,
    show app (app (app (Algebra.denote .b) (topStack n)) x) (app s ⊥) =
      app (topStack n) (app x (app s ⊥)) from Algebra.b_apply _ _ _, topStack_apply]
  have h : fields (0 : Fin (n + 1)) (app s ⊥) = app s ⊥ :: List.replicate n ⊤ := by
    simp [fields, List.ofFn_succ]
  rw [h, applyList]

def forwardTests (a : Behavior) (n : Nat) : Behavior :=
  (List.ofFn (forwardTest a n)).foldr (· ⊔ ·) ⊥

theorem forwardTests_zero (a : Behavior) : forwardTests a 0 = ⊥ := rfl

private theorem fold_sup_comp (ds : List Behavior) (g : Behavior) :
    Algebra.comp (ds.foldr (· ⊔ ·) ⊥) g =
      (ds.map (fun d => Algebra.comp d g)).foldr (· ⊔ ·) ⊥ := by
  induction ds with
  | nil =>
    apply ext
    intro x
    simp only [List.map_nil, List.foldr_nil, Behavior.comp_apply, bot_apply]
  | cons d ds ih =>
    apply ext
    intro x
    simp only [List.foldr_cons, List.map_cons, Behavior.comp_apply, sup_app]
    rw [← Behavior.comp_apply (ds.foldr _ _) g x, ih]

theorem forwardTests_succ (a : Behavior) (n : Nat) :
    forwardTests a (n + 1) =
      forward a (app (Algebra.denote .b) (topStack n)) (firstProject n) ⊔
      Algebra.comp (forwardTests a n) (shift n) := by
  rw [forwardTests, List.ofFn_succ, List.foldr_cons, forwardTest_zero, forwardTests,
    fold_sup_comp, List.map_ofFn]
  simp only [Function.comp_def, forwardTest_succ]

def nextForwardBody : Expr (Fin 5) :=
  tm[.j] @@ (tm[forwardTerm] @@ v4 @@ (tm[.b] @@ v2) @@ (tm[.b] @@ tm[.k] @@ (tm[.b] @@ v1))) @@
    (tm[.b] @@ v0 @@ (tm[.b] @@ (v3 @@ tm[shiftSelector]) @@ tm[Term.evalAt .top]))

def nextForward : Term := nextForwardBody.bindAll

private theorem denote_evalAt_top : (Algebra.denote (Term.evalAt .top) : Behavior) = evalAt ⊤ := by
  change evalAt (Algebra.denote .top) = _
  rw [denote_top]

theorem nextForward_apply (a : Behavior) (n : Nat) :
    applyList (Algebra.denote nextForward)
      [a, postOperator n, topStack n, ignore n, forwardTests a n] = forwardTests a (n + 1) := by
  have h := Expr.bindAll_apply nextForwardBody
    (Fin.cases (forwardTests a n) (Fin.cases (ignore n)
      (Fin.cases (topStack n) (Fin.cases (postOperator n) (Fin.cases a Fin.elim0)))))
  change applyList (Algebra.denote nextForward)
    [a, postOperator n, topStack n, ignore n, forwardTests a n] =
      app (app (Algebra.denote .j)
        (forward a (app (Algebra.denote .b) (topStack n)) (firstProject n)))
        (Algebra.comp (forwardTests a n)
          (Algebra.comp (app (postOperator n) (Algebra.denote shiftSelector))
            (Algebra.denote (Term.evalAt .top)))) at h
  rw [h, denote_evalAt_top, Behavior.j_apply, forwardTests_succ, shift]

private theorem fold_sup_base (ds : List Behavior) (z : Behavior) :
    ds.foldr (· ⊔ ·) z = ds.foldr (· ⊔ ·) ⊥ ⊔ z := by
  induction ds with
  | nil => exact (bot_sup_eq _).symm
  | cons d ds ih => simp only [List.foldr_cons, ih, sup_assoc]

def retractBody : Expr (Fin 4) :=
  tm[.j] @@ (tm[.j] @@ (v3 @@ v0 @@ v2) @@ (tm[.div] @@ (v3 @@ v0 @@ tm[.bottom]))) @@
    (v1 @@ v0)

def retractTerm : Term := retractBody.bindAll

theorem retractTerm_apply (a : Behavior) (n : Nat) :
    applyList (Algebra.denote retractTerm) [topStack n, ignore n, forwardTests a n] = retract a n := by
  apply ext
  intro x
  have h := Expr.bindAll_apply retractBody
    (Fin.cases x (Fin.cases (forwardTests a n) (Fin.cases (ignore n)
      (Fin.cases (topStack n) Fin.elim0))))
  change app (applyList (Algebra.denote retractTerm) [topStack n, ignore n, forwardTests a n]) x =
    app (app (Algebra.denote .j)
      (app (app (Algebra.denote .j) (app (app (topStack n) x) (ignore n)))
        (app div (app (app (topStack n) x) (Algebra.denote .bottom)))))
      (app (forwardTests a n) x) at h
  have hd : app (decode n) x = app (applyList x (List.replicate n ⊤)) (ignore n) := by
    rw [decode_apply, applyList_append, payloadSelector_eq]
    rfl
  rw [h, Behavior.j_apply, Behavior.j_apply, denote_bottom, topStack_apply, ← arityTest_apply,
    ← hd, retract, retraction, List.foldr_cons, fold_sup_base]
  change _ = app (arityTest n ⊔ (forwardTests a n ⊔ decode n)) x
  simp only [sup_app]
  ac_rfl

/-- Join the current width with the recursive call on its successor.
The five state arguments are the section, TOP stack, payload selector,
postcomposition operator and accumulated forwarding tests. -/
def widthBody : Expr (Fin 7) :=
  tm[.j] @@ (tm[.pair] @@ (tm[retractTerm] @@ v3 @@ v2 @@ v0) @@ v4) @@
    (v5 @@ (tm[packStep] @@ v1 @@ v4) @@ (tm[.b] @@ v3 @@ tm[Term.evalAt .top]) @@
      (tm[.b] @@ tm[.k] @@ v2) @@ (tm[.b] @@ tm[.b] @@ v1) @@
      (tm[nextForward] @@ v6 @@ v1 @@ v3 @@ v2 @@ v0))

def widthStep : Term := widthBody.bindAll

def widthState (a : Behavior) (n : Nat) : List Behavior :=
  [pack n, topStack n, ignore n, postOperator n, forwardTests a n]

theorem widthStep_apply (a g : Behavior) (n : Nat) :
    applyList (app (app (Algebra.denote widthStep) a) g) (widthState a n) =
      Algebra.pair (retract a n) (pack n) ⊔ applyList g (widthState a (n + 1)) := by
  have h := Expr.bindAll_apply widthBody
    (Fin.cases (forwardTests a n) (Fin.cases (postOperator n) (Fin.cases (ignore n)
      (Fin.cases (topStack n) (Fin.cases (pack n) (Fin.cases g (Fin.cases a Fin.elim0)))))))
  change applyList (app (app (Algebra.denote widthStep) a) g) (widthState a n) =
    app (app (Algebra.denote .j) (Algebra.pair
      (applyList (Algebra.denote retractTerm) [topStack n, ignore n, forwardTests a n]) (pack n)))
      (applyList g [
        app (app (Algebra.denote packStep) (postOperator n)) (pack n),
        Algebra.comp (topStack n) (Algebra.denote (Term.evalAt .top)),
        Algebra.comp (Algebra.denote .k) (ignore n),
        Algebra.comp (Algebra.denote .b) (postOperator n),
        applyList (Algebra.denote nextForward)
          [a, postOperator n, topStack n, ignore n, forwardTests a n]]) at h
  rw [h, denote_evalAt_top, Behavior.j_apply, retractTerm_apply, ← pack_succ, ← topStack_succ,
    ← ignore_succ, ← postOperator_succ, nextForward_apply, widthState]

def widths (a : Behavior) : Behavior :=
  applyList (fixed (app (Algebra.denote widthStep) a)) (widthState a 0)

def operatorBody : Expr (Fin 1) :=
  tm[.leastFixedPoint] @@ (tm[widthStep] @@ v0) @@ tm[.continuation] @@
    tm[.identity] @@ tm[.identity] @@ tm[.identity] @@ tm[.bottom]

def operatorTerm : Term := operatorBody.bindAll

theorem operatorTerm_apply (a : Behavior) : app (Algebra.denote operatorTerm) a = widths a := by
  have h := Expr.bindAll_apply operatorBody (Fin.cases a Fin.elim0)
  change app (Algebra.denote operatorTerm) a =
    applyList (app (Algebra.denote .leastFixedPoint) (app (Algebra.denote widthStep) a))
      [continuation, Algebra.denote .identity, Algebra.denote .identity, Algebra.denote .identity, Algebra.denote .bottom] at h
  rw [h, denote_bottom, leastFixedPoint_apply, widths, widthState, pack_zero, forwardTests_zero]
  rfl

private theorem codeList (xs : List Behavior) :
    ∃ cs : List Observation.Code, cs.map ofCode = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨cs, rfl⟩ := ih
    induction x using Quotient.inductionOn with | h c
    exact ⟨c :: cs, rfl⟩

private theorem embed_fixed_stack_le (f : Behavior) (z : Completion) (xs : List Behavior)
    (h : ∀ k, Completion.embed (applyList (unfold f k) xs) ≤ z) :
    Completion.embed (applyList (fixed f) xs) ≤ z := by
  obtain ⟨cs, rfl⟩ := codeList xs
  induction f using Quotient.inductionOn with | h f
  intro args htrace
  have hobs := (trace_iff_applyList_ne_bot _ _).mp htrace
  change applyList (applyList (fixed (ofCode f)) (cs.map ofCode)) (args.map ofCode) ≠ ⊥ at hobs
  rw [← applyList_append, ← List.map_append, fixed_ofCode, ← ofCode_applyArgs] at hobs
  obtain ⟨m, hm⟩ := (Observation.converges_applyArgs _ _).mp ((converges_iff_ne_bot _).mpr hobs)
  obtain ⟨k, hk⟩ := (Observation.fixed_succeeds_iff _ _).mp hm
  have hpos := (converges_iff_ne_bot _).mp ((Observation.converges_applyArgs _ _).mpr ⟨m, hk⟩)
  rw [ofCode_applyArgs, ← unfold_ofCode, List.map_append, applyList_append] at hpos
  exact h k ((trace_iff_applyList_ne_bot _ _).mpr hpos)

set_option maxHeartbeats 1500000 in
theorem embed_widths_le_iff (a : Behavior) (z : Completion) : Completion.embed (widths a) ≤ z ↔
    ∀ n, Completion.embed (Algebra.pair (retract a n) (pack n)) ≤ z := by
  rw [widths]
  set f := app (Algebra.denote widthStep) a
  constructor
  · intro hz n
    suffices h : ∀ m k, Algebra.pair (retract a (m + k)) (pack (m + k)) ≤
        applyList (fixed f) (widthState a m) by
      have hk := h 0 n
      rw [Nat.zero_add] at hk
      exact ((Completion.embed_le_iff _ _).mpr hk).trans hz
    intro m k
    induction k generalizing m with
    | zero => rw [Nat.add_zero, fixed_unfold f, widthStep_apply]; exact le_sup_left
    | succ k ih =>
      rw [fixed_unfold f, widthStep_apply]
      refine le_trans ?_ le_sup_right
      simpa only [Nat.succ_add, Nat.add_succ] using ih (m + 1)
  · intro hz
    apply embed_fixed_stack_le
    suffices h : ∀ k m, Completion.embed (applyList (unfold f k) (widthState a m)) ≤ z by
      exact fun k => h k 0
    intro k
    induction k with
    | zero => intro m; simp only [unfold, applyList_bot]; exact Completion.embed_bot_le _
    | succ k ih =>
      intro m
      rw [unfold, widthStep_apply, Completion.embed_sup]
      exact sup_le (hz m) (ih (m + 1))

theorem widths_le_iff (a z : Behavior) : widths a ≤ z ↔
    ∀ n, Algebra.pair (retract a n) (pack n) ≤ z := by
  simpa only [Completion.embed_le_iff] using embed_widths_le_iff a (Completion.embed z)

/-- The compact program is the operational least fixed point of the
width-indexed decoder, arity and forwarding operator. -/
def term : Term := .app .leastFixedPoint operatorTerm

theorem term_eq_A : Completion.embed (Algebra.denote term) = Completion.A := by
  change Completion.embed (app (Algebra.denote .leastFixedPoint) (Algebra.denote operatorTerm)) = _
  rw [leastFixedPoint_apply]
  apply le_antisymm
  · apply (Completion.embed_fixed_le_iff _ _).mpr
    intro k
    induction k with
    | zero => exact Completion.embed_bot_le _
    | succ k ih =>
      rw [unfold, operatorTerm_apply, embed_widths_le_iff]
      exact embed_pair_retract_le_A ih
  · apply A_le_embed_of_widths
    apply (widths_le_iff _ _).mp
    rw [← operatorTerm_apply, ← fixed_unfold]

end Hstar.AConstructor
