module

public import Hstar.GenericABind.FastPaths
public import Hstar.GenericABind.Search
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.FullAdequacy
public import Hstar.GenericABind.ReducerLaws
import Hstar.A.Join

/-! The equation-producing part of scoped head reduction. Readback encloses
the whole pending spine in every surrounding lambda and pair frame.
Nominal head inspection has its own bounded results in GenericABindSearch. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

structure Rewrite {n : Nat} (source : Expr n) where
  result : Expr n
  forward : Less source result
  backward : Less result source

structure Spine (n : Nat) (source : Expr n) where
  binders : Nat
  head : Expr (n + binders)
  args : List (Expr (n + binders))
  readback : (args.foldl Expr.app head).lamMany binders = source

def splitApps {n : Nat} : (t : Expr n) → (pending : List (Expr n)) →
    { p : Expr n × List (Expr n) // p.2.foldl Expr.app p.1 = pending.foldl Expr.app t }
  | .app f x, pending => splitApps f (x :: pending)
  | t, pending => ⟨(t, pending), rfl⟩

def Spine.ofBody {n : Nat} (k : Nat) (t : Expr (n + k)) : Spine n (t.lamMany k) :=
  let p := splitApps t []
  ⟨k, p.val.1, p.val.2, congrArg (Expr.lamMany k) p.property⟩

def splitSpine {n : Nat} : (fuel k : Nat) → (t : Expr (n + k)) → Spine n (t.lamMany k)
  | fuel + 1, k, .lam b => splitSpine fuel (k + 1) b
  | _, k, t => Spine.ofBody k t

theorem reverse_tuple {α : Type} {k : Nat} (xs : List α) (h : xs.length = k) :
    (List.ofFn (fun i : Fin k => xs.reverse[i.val]'(by simp [h]))).reverse = xs := by
  apply List.reverse_inj.mp
  rw [List.reverse_reverse]
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn]

def Rewrite.retractOperandEq {n : Nat} (a : Nat) {x y : Expr n} (h : x = y)
    (r : Rewrite ((Expr.atom (.retract a)).app x)) :
    Rewrite ((Expr.atom (.retract a)).app y) := h ▸ r

/-- Try literal, substitution-stable cases of the live retraction.
Only variables bound outside the operand are left for a later beta step. -/
def matchRetraction {n : Nat} (a : Nat) (operand : Expr n) :
    Option (Rewrite ((Expr.atom (.retract a)).app operand)) :=
  let p := splitSpine (exprSize operand) 0 operand
  match he : p.head with
  | .var i =>
    if hi : i.val < p.binders then
      have eq : (p.args.foldl Expr.app (.var i)).lamMany p.binders = operand := by
        rw [← he]
        exact p.readback
      have law := contextual_retract_boundHead a i hi p.args
      some (Rewrite.retractOperandEq a eq ⟨.code .top, law.1, law.2⟩)
    else none
  | .code .top =>
    have eq : (p.args.foldl Expr.app (.code .top)).lamMany p.binders = operand := by
      rw [← he]
      exact p.readback
    have law := contextual_retract_topSpine a p.args
    some (Rewrite.retractOperandEq a eq ⟨.code .top, law.1, law.2⟩)
  | .atom (.sec b) =>
    have eq : (p.args.foldl Expr.app (.atom (.sec b))).lamMany p.binders = operand := by
      rw [← he]
      exact p.readback
    if hab : b = a then
      match ha : p.args with
      | [] =>
        have law := contextual_retract_literalMismatch (n := n) (k := p.binders) a b []
          (.inr (by simp))
        some (Rewrite.retractOperandEq a (ha ▸ eq) ⟨.code .top, law.1, law.2⟩)
      | x :: xs =>
        if hlen : xs.length = p.binders then
          let fields : Fin p.binders → Expr (n + p.binders) := fun i =>
            xs.reverse[i.val]'(by simp [hlen])
          have hfields : (List.ofFn fields).reverse = xs := reverse_tuple xs hlen
          have eq' : sectionSpine a x fields = operand := by
            rw [sectionSpine, hfields, ← hab, ← List.foldl_cons, ← ha]
            exact eq
          have law := contextual_retract_sectionSpine a x fields
          some (Rewrite.retractOperandEq a eq' ⟨spineResult x fields, law.1, law.2⟩)
        else
          have law := contextual_retract_literalMismatch (k := p.binders) a b (x :: xs)
            (.inr (by simpa using hlen))
          some (Rewrite.retractOperandEq a (ha ▸ eq) ⟨.code .top, law.1, law.2⟩)
    else
      have law := contextual_retract_literalMismatch a b p.args (.inl hab)
      some (Rewrite.retractOperandEq a eq ⟨.code .top, law.1, law.2⟩)
  | _ => none

theorem matchRetraction_boundHead_scope :
    (matchRetraction 0 (.lam (.app (.var 0) (.var 1)) : Expr 1)).map Rewrite.result =
      some (.code .top) ∧
    (matchRetraction 0 (.lam (.app (.var 1) (.var 0)) : Expr 1)).map Rewrite.result =
      none := by
  exact ⟨rfl, rfl⟩

private theorem Rewrite.retractOperandEq_result {n : Nat} (a : Nat) {x y : Expr n}
    (h : x = y) (r : Rewrite ((Expr.atom (.retract a)).app x)) :
    (Rewrite.retractOperandEq a h r).result = r.result := by
  subst y
  rfl

private theorem spineResult_head_cases {n k : Nat} (a : Nat) (x : Expr (n + k))
    (fields : Fin k → Expr (n + k)) :
    (∃ u v, spineResult x fields = .join u v) ∨
      sectionSpine a x fields = (Expr.atom (.sec a)).app (spineResult x fields) := by
  cases k with
  | zero =>
    right
    simp [sectionSpine, spineResult, roundPayload, Expr.lamMany, ReadbackScope.extend, Expr.subst_identity]
  | succ k =>
    left
    unfold spineResult
    rw [List.ofFn_succ]
    exact ⟨_, _, rfl⟩

/-- The only literal retraction step that can continue at an ordinary
head is cancellation with no leading lambdas. -/
theorem matchRetraction_result_cases {n : Nat} (a : Nat) (operand : Expr n)
    {r : Rewrite ((Expr.atom (.retract a)).app operand)} (h : matchRetraction a operand = some r) :
    r.result = .code .top ∨ (∃ x y, r.result = .join x y) ∨
      operand = (Expr.atom (.sec a)).app r.result := by
  unfold matchRetraction at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact Or.inl (Rewrite.retractOperandEq_result _ _ _)
    · cases h
  · cases h
    exact Or.inl (Rewrite.retractOperandEq_result _ _ _)
  · rename_i b he
    let p := splitSpine (exprSize operand) 0 operand
    split at h
    · rename_i hab
      split at h
      · cases h
        exact Or.inl (Rewrite.retractOperandEq_result _ _ _)
      · rename_i x xs hargs
        split at h
        · rename_i hlen
          cases h
          rw [Rewrite.retractOperandEq_result]
          let fields : Fin p.binders → Expr (n + p.binders) :=
            fun i => xs.reverse[i.val]'(by simpa only [List.length_reverse, hlen] using i.isLt)
          have heq : sectionSpine a x fields = operand := by
            rw [sectionSpine, reverse_tuple xs hlen, ← hab, ← List.foldl_cons, ← hargs, ← he]
            exact p.readback
          exact Or.inr ((spineResult_head_cases a x fields).imp_right (heq.symm.trans ·))
        · cases h
          exact Or.inl (Rewrite.retractOperandEq_result _ _ _)
    · cases h
      exact Or.inl (Rewrite.retractOperandEq_result _ _ _)
  · cases h

theorem contextual_beta {n : Nat} (body : Expr (n + 1)) (x : Expr n) :
    let t := body.lam.app x
    let u := body.subst (Fin.cases x Expr.var)
    Less t u ∧ Less u t := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_app, Expr.denote_lam_apply, Expr.denote_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- A live retraction preserves the binder's join of pair instances. -/
theorem contextual_retract_bind {n : Nat} (a : Nat) (body : Expr (n + 2)) :
    let t := Expr.app (.atom (.retract a)) body.bind
    let u := (Expr.app (.atom (.retract a)) body).bind
    Less t u ∧ Less u t := by
  dsimp only
  have eq (budget : Nat) (ts : Tests) (hs : ts.Safe budget) (env : Fin n → Behavior) :
      let atoms := atomValue budget (ts.realize budget) (fun _ => false)
      (Expr.app (.atom (.retract a)) body.bind).denote atoms env =
        ((Expr.app (.atom (.retract a)) body).bind).denote atoms env := by
    dsimp only
    rw [Expr.denote_app, Expr.denote_atom, Expr.denote_bind, Expr.denote_bind]
    apply aBind_preservesJoin_comm _ _ _ (ts.realize_preservesJoin hs a)
    intro r s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply,
      Expr.denote_app, Expr.denote_atom]
    rfl
  exact ⟨less_of_realized_assignments assigned_dominance (fun b ts h e => (eq b ts h e).le),
    less_of_realized_assignments assigned_dominance (fun b ts h e => (eq b ts h e).ge)⟩

structure ReducerState (n : Nat) where
  depth : Nat
  frames : Context depth n
  focus : Expr depth
  pending : List (Expr depth)

def ReducerState.start {n : Nat} (t : Expr n) : ReducerState n := ⟨n, .hole, t, []⟩

def ReducerState.readback {n : Nat} (s : ReducerState n) : Expr n :=
  s.frames.fill (s.pending.foldl Expr.app s.focus)

structure ReducerStep {n : Nat} (source : ReducerState n) where
  state : ReducerState n
  forward : Less source.readback state.readback
  backward : Less state.readback source.readback

theorem Less.foldl_app {n : Nat} {x y : Expr n} (h : Less x y) (xs : List (Expr n)) :
    Less (xs.foldl Expr.app x) (xs.foldl Expr.app y) := by
  induction xs generalizing x y with
  | nil => exact h
  | cons arg xs ih => exact ih (h.app (Less.refl arg))

def Expr.closeLambdas : {n : Nat} → Expr n → Expr 0
  | 0, t => t
  | _ + 1, t => t.lam.closeLambdas

theorem Less.closeLambdas {n : Nat} {t u : Expr n} (h : Less t u) :
    Less t.closeLambdas u.closeLambdas := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.lam

theorem Expr.denote_closeLambdas {n : Nat} (t : Expr n) (atoms : Atom → Behavior)
    (ambient : Fin 0 → Behavior) (env : Fin n → Behavior) :
    applyList (t.closeLambdas.denote atoms ambient) (List.ofFn env).reverse = t.denote atoms env := by
  induction n with
  | zero =>
    have h : ambient = env := funext (fun i => Fin.elim0 i)
    subst ambient
    rfl
  | succ n ih =>
    rw [Expr.closeLambdas, List.ofFn_succ, List.reverse_cons, applyList_append, ih]
    change Behavior.app (t.lam.denote atoms (fun i => env i.succ)) (env 0) = _
    rw [Expr.denote_lam_apply]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- An open contextual comparison can be used after arbitrary closing
substitutions, including substitutions that contain live pairs. -/
theorem Less.closing_subst {n : Nat} {t u : Expr n} (h : Less t u) (σ : Fin n → Expr 0) :
    Less (t.subst σ) (u.subst σ) := by
  let args := (List.ofFn σ).reverse
  have hread (x : Expr n) :
      Less (args.foldl Expr.app x.closeLambdas) (x.subst σ) ∧
        Less (x.subst σ) (args.foldl Expr.app x.closeLambdas) := by
    apply contextual_eq_of_denote assigned_dominance
    intro atoms env
    simp only [args, Expr.denote_foldl_app, List.map_reverse, List.map_ofFn, Function.comp_def,
      Expr.denote_closeLambdas, Expr.denote_subst]
  exact (hread t).2.trans ((h.closeLambdas.foldl_app args).trans (hread u).1)

/-- The exact syntax emitted by the matcher is valid after any closing
substitution of the ambient variables. -/
def Rewrite.close {n : Nat} {t : Expr n} (r : Rewrite t) (σ : Fin n → Expr 0) :
    Rewrite (t.subst σ) :=
  ⟨r.result.subst σ, r.forward.closing_subst σ, r.backward.closing_subst σ⟩

def ReducerState.replace {n : Nat} (s : ReducerState n) (r : Rewrite s.focus) : ReducerStep s :=
  ⟨{ s with focus := r.result }, (r.forward.foldl_app s.pending).fill s.frames,
    (r.backward.foldl_app s.pending).fill s.frames⟩

/-- The stack is moved under a pair binder only after shifting its free
indices by two. Both pair fields remain bound across the full spine. -/
theorem contextual_bind_stack {n : Nat} (body : Expr (n + 2)) (xs : List (Expr n)) :
    let inner := (xs.map (fun x => x.rename (fun i => i.succ.succ))).foldl Expr.app body
    Less (xs.foldl Expr.app body.bind) inner.bind ∧ Less inner.bind (xs.foldl Expr.app body.bind) := by
  induction xs generalizing body with
  | nil => exact ⟨Less.refl _, Less.refl _⟩
  | cons x xs ih =>
    have h := contextual_bind_apply body x
    exact ⟨(h.1.foldl_app xs).trans (ih _).1, (ih _).2.trans (h.2.foldl_app xs)⟩

def ReducerState.step {n : Nat} : (s : ReducerState n) → Option (ReducerStep s)
  | ⟨depth, frames, .app f x, xs⟩ =>
    some ⟨⟨depth, frames, f, x :: xs⟩, Less.refl _, Less.refl _⟩
  | ⟨depth, frames, .code (.app f x), xs⟩ =>
    have law : Less (Expr.code (n := depth) (.app f x)) ((Expr.code f).app (.code x)) ∧
        Less ((Expr.code f).app (.code x)) (Expr.code (.app f x)) := by
      apply contextual_eq_of_denote assigned_dominance
      intro atoms env
      simp only [Expr.denote_code, Expr.denote_app]
      rfl
    some ⟨⟨depth, frames, .code f, .code x :: xs⟩,
      (law.1.foldl_app xs).fill frames, (law.2.foldl_app xs).fill frames⟩
  | ⟨depth, frames, .lam b, x :: xs⟩ =>
    let law := contextual_beta b x
    let result : Expr depth := b.subst (fun i => Fin.cases x (fun j : Fin depth => .var j) i)
    some ⟨⟨depth, frames, result, xs⟩,
      by simpa only [readback, List.foldl_cons, result] using (law.1.foldl_app xs).fill frames,
      by simpa only [readback, List.foldl_cons, result] using (law.2.foldl_app xs).fill frames⟩
  | ⟨depth, frames, .lam b, []⟩ =>
    some ⟨⟨depth + 1, frames.comp (.lam .hole), b, []⟩,
      by simpa only [readback, List.foldl_nil, Context.fill_comp, Context.fill] using Less.refl (frames.fill b.lam),
      by simpa only [readback, List.foldl_nil, Context.fill_comp, Context.fill] using Less.refl (frames.fill b.lam)⟩
  | ⟨depth, frames, .bind b, xs⟩ =>
    let law := contextual_bind_stack b xs
    some ⟨⟨depth + 2, frames.comp (.bind .hole), b,
        xs.map (fun x => x.rename (fun i => i.succ.succ))⟩,
      by simpa only [readback, Context.fill_comp, Context.fill] using law.1.fill frames,
      by simpa only [readback, Context.fill_comp, Context.fill] using law.2.fill frames⟩
  | ⟨depth, frames, .atom (.retract a), .bind b :: xs⟩ =>
    let law := contextual_retract_bind a b
    some ⟨⟨depth, frames, ((.atom (.retract a) : Expr (depth + 2)).app b).bind, xs⟩,
      (law.1.foldl_app xs).fill frames, (law.2.foldl_app xs).fill frames⟩
  | ⟨depth, frames, .atom (.retract a), x :: xs⟩ =>
    (matchRetraction a x).map fun r =>
      ⟨⟨depth, frames, r.result, xs⟩, (r.forward.foldl_app xs).fill frames,
        (r.backward.foldl_app xs).fill frames⟩
  | _ => none

/-- Reusable steps can be composed without dropping any scope frame or
pending argument from the resulting state. -/
def ReducerState.reduce {n : Nat} : (fuel : Nat) → (s : ReducerState n) → ReducerStep s
  | 0, s => ⟨s, Less.refl _, Less.refl _⟩
  | fuel + 1, s =>
    match s.step with
    | none => ⟨s, Less.refl _, Less.refl _⟩
    | some r =>
      let tail := r.state.reduce fuel
      ⟨tail.state, r.forward.trans tail.forward, tail.backward.trans r.backward⟩

/-- Read back before nominal inspection. This also restores the lambda
and pair scopes if inspection begins from a suspended reusable step. -/
def ReducerState.inspect (s : ReducerState 0) (fuel complexity : Nat) : HeadSearch :=
  ⟨s.readback.nameBound, s.readback, [], LiveAt.of_bound (Nat.le_refl _),
    LiveStack.nil _, fuel, complexity⟩

/-- Regression for readback through a retraction's operand. The payload
uses both fields of the pair opened while inspecting that operand. -/
def scopedPayloadExample (a : Nat) : Expr 0 :=
  (Expr.atom (.retract a)).app
    (.bind ((Expr.atom (.sec a)).app ((Expr.var 1).app (.var 0))))

theorem scopedPayloadExample_readback (a : Nat) :
    ((ReducerState.start (scopedPayloadExample a)).reduce 3).state.readback =
      .bind ((Expr.atom (.retract a)).app ((Expr.atom (.sec a)).app ((Expr.var 1).app (.var 0)))) := by
  rfl

theorem scopedPayloadExample_cancels :
    ((ReducerState.start (scopedPayloadExample 0)).reduce 5).state.readback =
      .bind ((Expr.var 1).app (.var 0)) := by
  rfl

/-- Both pair binders are still present after descending to the variable
head. Readback also restores the lambda around the whole spine. -/
theorem nestedPairHead_readback :
    ((ReducerState.start nestedPairHead).reduce 7).state.readback = nestedPairHead := by
  rfl

/-- Call a pair-producing expression twice, then use the first
retraction on the second section of BOT. -/
def callPairTwice (n : Nat) : Expr n :=
  .lam (.app (.var 0) (.lam (.lam (.app (.var 2)
    (.lam (.lam (.app (.var 3) (.app (.var 0) (.code .bot)))))))))

def pairCallbackBody (n : Nat) : Expr (n + 2) :=
  .lam (.app (.app (.var 0) (.var 2)) (.var 1))

def copiedBinderExample : Expr 0 :=
  (callPairTwice 0).app (pairCallbackBody 0).bind

def sharedBinderExample : Expr 0 :=
  ((callPairTwice 2).app (pairCallbackBody 0)).bind

theorem copiedBinderExample_readback :
    ((ReducerState.start copiedBinderExample).reduce 40).state.readback = independentPairMismatch := by
  rfl

theorem sharedBinderExample_readback :
    ((ReducerState.start sharedBinderExample).reduce 40).state.readback = sharedPairCancellation := by
  rfl

theorem scopedReducer_pair_sharing :
    Less sharedBinderExample copiedBinderExample ∧ ¬ Less copiedBinderExample sharedBinderExample := by
  have hs₁ := ((ReducerState.start sharedBinderExample).reduce 40).forward
  have hc₂ := ((ReducerState.start copiedBinderExample).reduce 40).backward
  rw [sharedBinderExample_readback] at hs₁
  rw [copiedBinderExample_readback] at hc₂
  exact ⟨hs₁.trans (strict_pair_sharing.1.trans hc₂),
    fun h => strict_pair_sharing.2 (hc₂.trans (h.trans hs₁))⟩

end Hstar.GenericABind
