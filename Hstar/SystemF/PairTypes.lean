module

public import Hstar.A.Applications
public import Hstar.DependentTypeClosure
public import Hstar.SystemF.Syntax
import Hstar.A.Reduction
import Hstar.CastComposition
import Hstar.ClosedLambda
import Hstar.Hereditary.FunctorialClosure

/-!
# Pair binding under arrows

A positive variable action is the retraction, and a negative one is the
section. An arrow reverses the action in its domain. At a quantifier, A
binds a fresh pair whose retraction is positive in the body, independently
of the ambient polarity. The actions of free variables keep their ambient
polarity.

A quantified body whose result comes from its own bound variable, or from
another quantifier with the same property, has join-preserving instances
at the packed pairs. This gives a composition bound even when free
variable actions do not preserve joins.
-/

@[expose] public section

namespace Hstar.SystemF

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction (IsClosure arrow)
open Hereditary (arrow_preservesJoin identity_le_arrow)

local notation "TOP" => (Top.top : Behavior)

namespace Ty

def pairBodyEnv {n : Nat} {α : Type} (env : Fin n → Expr α × Expr α)
    (pos : Bool) : Fin (n + 1) → Expr (Option (Option α)) × Expr (Option (Option α)) :=
  let r : Expr (Option (Option α)) := .var (some none)
  let s : Expr (Option (Option α)) := .var none
  Fin.cases (if pos then (r, s) else (s, r))
    (fun i => ((env i).1.rename (some ∘ some), (env i).2.rename (some ∘ some)))

/-- Compile either polarity of a type. The environment supplies the two
actions of each free type variable in positive, negative order. -/
def compileAction {n : Nat} {α : Type} (env : Fin n → Expr α × Expr α)
    (pos : Bool) : Ty n → Expr α
  | .var i => if pos then (env i).1 else (env i).2
  | .arr a b =>
    .app (.app (.const .typeArrow) (a.compileAction env (!pos))) (b.compileAction env pos)
  | .all b =>
    .app (.const .aConstructor)
      (b.compileAction (pairBodyEnv env pos) pos).abstractOptimized.abstractOptimized

/-- Interpret the compiled action at concrete pairs. -/
def action {n : Nat} (t : Ty n) (pos : Bool) (ρ : Fin n → Behavior × Behavior) : Behavior :=
  Algebra.eval (fun i : Bool × Fin n => if i.1 then (ρ i.2).1 else (ρ i.2).2)
    (t.compileAction (fun i => (.var (true, i), .var (false, i))) pos)

def extendPair {n : Nat} (pos : Bool) (ρ : Fin n → Behavior × Behavior) (r s : Behavior) :
    Fin (n + 1) → Behavior × Behavior :=
  Fin.cases (if pos then (r, s) else (s, r)) ρ

private theorem eval_compileAction_congr {n : Nat} (t : Ty n) (pos : Bool) {α β : Type}
    (env : Fin n → Expr α × Expr α) (env' : Fin n → Expr β × Expr β)
    (v : α → Behavior) (v' : β → Behavior)
    (h : ∀ i, Algebra.eval v (env i).1 = Algebra.eval v' (env' i).1 ∧
      Algebra.eval v (env i).2 = Algebra.eval v' (env' i).2) :
    Algebra.eval v (t.compileAction env pos) = Algebra.eval v' (t.compileAction env' pos) := by
  induction t generalizing α β pos with
  | var i =>
    cases pos
    · exact (h i).2
    · exact (h i).1
  | arr a b iha ihb =>
    simp only [compileAction, Algebra.eval, iha _ _ _ _ _ h, ihb _ _ _ _ _ h]
  | all b ih =>
    simp only [compileAction, Algebra.eval]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    change Algebra.app (Algebra.app _ r) s = Algebra.app (Algebra.app _ r) s
    simp only [Algebra.abstractOptimized_apply]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases pos <;> exact ⟨rfl, rfl⟩
    · simpa only [pairBodyEnv, Fin.cases_succ, Algebra.eval_rename, Function.comp_apply, Algebra.extend] using h j

/-- Compile the positive action of a closed type to a finite term. -/
def closedPairCast (t : Ty 0) : Term :=
  (t.compileAction Fin.elim0 true).close

theorem denote_closedPairCast (t : Ty 0) :
    (Algebra.denote t.closedPairCast : Behavior) = t.action true Fin.elim0 := by
  rw [closedPairCast, Algebra.denote_close, action]
  exact eval_compileAction_congr _ _ _ _ _ _ (fun i => Fin.elim0 i)

theorem action_var {n : Nat} (i : Fin n) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    (Ty.var i).action pos ρ = if pos then (ρ i).1 else (ρ i).2 := by
  cases pos <;> rfl

theorem action_arr {n : Nat} (a b : Ty n) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    (Ty.arr a b).action pos ρ = arrow (a.action (!pos) ρ) (b.action pos ρ) := rfl

/-- The compiled callback for one quantified body. -/
def pairGenerator {n : Nat} (b : Ty (n + 1)) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    Behavior :=
  let body := b.compileAction (pairBodyEnv (fun i => (.var (true, i), .var (false, i))) pos) pos
  Algebra.eval (fun i : Bool × Fin n => if i.1 then (ρ i.2).1 else (ρ i.2).2)
    body.abstractOptimized.abstractOptimized

theorem action_all {n : Nat} (b : Ty (n + 1)) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    b.all.action pos ρ = app aConstructor (b.pairGenerator pos ρ) := rfl

theorem pairGenerator_apply {n : Nat} (b : Ty (n + 1)) (pos : Bool)
    (ρ : Fin n → Behavior × Behavior) (r s : Behavior) :
    app (app (b.pairGenerator pos ρ) r) s = b.action pos (extendPair pos ρ r s) := by
  unfold pairGenerator action
  change Algebra.app (Algebra.app _ r) s = _
  simp only [Algebra.abstractOptimized_apply]
  apply eval_compileAction_congr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases pos <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Reversing polarity and exchanging the free actions gives the same
operator. The quantifier binds its own retraction in either case. -/
theorem action_swap {n : Nat} (t : Ty n) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    t.action (!pos) (fun i => ((ρ i).2, (ρ i).1)) = t.action pos ρ := by
  induction t generalizing pos with
  | var i => cases pos <;> rfl
  | arr a b iha ihb =>
    rw [action_arr, action_arr, ihb]
    exact congrArg (fun x => arrow x (b.action pos ρ)) (iha (!pos) ρ)
  | all b ih =>
    rw [action_all, action_all]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    rw [pairGenerator_apply, pairGenerator_apply]
    have he : extendPair (!pos) (fun i => ((ρ i).2, (ρ i).1)) r s =
        fun i => ((extendPair pos ρ r s i).2, (extendPair pos ρ r s i).1) := by
      cases pos <;> funext i <;> exact Fin.cases rfl (fun _ => rfl) i
    rw [he, ih]

theorem action_closed_negative_eq_positive (t : Ty 0) :
    t.action false Fin.elim0 = t.action true Fin.elim0 := by
  have he : (fun i : Fin 0 => ((Fin.elim0 i : Behavior × Behavior).2, (Fin.elim0 i : Behavior × Behavior).1)) =
      Fin.elim0 := funext (fun i => Fin.elim0 i)
  simpa only [Bool.not_true, he] using t.action_swap true Fin.elim0

/-- The cast of a closed arrow uses the same type cast in its domain
that the type compiler uses when the domain stands alone. -/
theorem denote_closedPairCast_arr (a b : Ty 0) :
    (Algebra.denote (a.arr b).closedPairCast : Behavior) =
      arrow (Algebra.denote a.closedPairCast) (Algebra.denote b.closedPairCast) := by
  rw [denote_closedPairCast, action_arr, Bool.not_true, action_closed_negative_eq_positive,
    denote_closedPairCast, denote_closedPairCast]

/-- Pair actions respect renaming, also across an A binder. -/
theorem action_rename {n p : Nat} (t : Ty n) (σ : Fin n → Fin p) (pos : Bool)
    (ρ : Fin p → Behavior × Behavior) :
    (t.rename σ).action pos ρ = t.action pos (ρ ∘ σ) := by
  induction t generalizing p pos with
  | var i =>
    rw [rename, action_var, action_var]
    rfl
  | arr a b iha ihb =>
    rw [rename, action_arr, action_arr, iha, ihb]
  | all b ih =>
    rw [rename, action_all, action_all]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    rw [pairGenerator_apply, pairGenerator_apply, ih]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases pos <;> rfl
    · rfl

/-- In ∀α. α → B, with α absent from B, the fresh section can take
its greatest value TOP. This computes both ambient actions. -/
theorem action_all_var_arr {n : Nat} (b : Ty n) (pos : Bool) (ρ : Fin n → Behavior × Behavior) :
    (Ty.arr (.var 0) (b.rename Fin.succ)).all.action pos ρ = arrow TOP (b.action pos ρ) := by
  let body := Ty.arr (.var 0) (b.rename Fin.succ)
  have he (r s : Behavior) :
      app (app (body.pairGenerator pos ρ) r) s = arrow s (b.action pos ρ) := by
    rw [pairGenerator_apply, show body = _ from rfl, action_arr, action_var, action_rename]
    cases pos <;> rfl
  change body.all.action pos ρ = _
  rw [action_all]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    rw [applyList, he]
    exact TypeConstruction.arrow_mono le_top le_rfl
  · have hp : Algebra.Admissible (⊥ : Behavior) TOP := by
      apply (Algebra.admissible_iff _ _).mpr
      intro x
      change app ⊥ (app TOP x) ≤ x
      rw [bot_apply]
      exact bot_le
    have h := aBind_instance_le (body.pairGenerator pos ρ) [] hp
    simpa only [applyList, he] using h

/-- A free result can pass the outer section's failure to preserve
joins through the inner quantifier. -/
theorem action_all_var_arr_preservesJoin_iff {n : Nat} (b : Ty n) (pos : Bool)
    (ρ : Fin n → Behavior × Behavior) :
    PreservesJoin ((Ty.arr (.var 0) (b.rename Fin.succ)).all.action pos ρ) ↔
      PreservesJoin (b.action pos ρ) := by
  rw [action_all_var_arr]
  constructor
  · intro h x y
    let k : Behavior := Algebra.denote .k
    have he := congrArg (fun f => app f (⊥ : Behavior)) (h (app k x) (app k y))
    simpa only [TypeConstruction.arrow_apply, sup_app, k, k_apply] using he
  · exact arrow_preservesJoin _

/-- The result after following arrow codomains is the given variable or
is itself quantified. -/
def resultAt {n : Nat} (i : Fin n) : Ty n → Prop
  | .var j => j = i
  | .arr _ b => b.resultAt i
  | .all _ => True

/-- Every quantifier has a body whose result is its own variable or is
itself quantified, possibly after following arrow codomains. -/
def BindsResult {n : Nat} : Ty n → Prop
  | .var _ => True
  | .arr a b => a.BindsResult ∧ b.BindsResult
  | .all b => b.BindsResult ∧ b.resultAt 0

private theorem action_preservesJoin_of_result {n : Nat} (t : Ty n) (ht : t.BindsResult)
    (pos : Bool) (ρ : Fin n → Behavior × Behavior)
    {i : Fin n} (hi : t.resultAt i)
    (h : PreservesJoin (if pos then (ρ i).1 else (ρ i).2)) :
    PreservesJoin (t.action pos ρ) := by
  induction t with
  | var j =>
    rw [action_var, show j = i from hi]
    exact h
  | arr a b _ ih =>
    rw [action_arr]
    exact arrow_preservesJoin _ (ih ht.2 ρ hi h)
  | all b ih =>
    rw [action_all]
    apply Hereditary.aBind_preservesJoin_of_joinPairs
    intro r s _ hr
    rw [pairGenerator_apply]
    exact ih ht.1 _ ht.2 (by cases pos <;> exact hr)

/-- Compose two assignments of positive and negative actions pointwise.
The negative component composes in reverse order. -/
def compActions {n : Nat} (ρ σ : Fin n → Behavior × Behavior) :
    Fin n → Behavior × Behavior :=
  fun i => (Algebra.comp (ρ i).1 (σ i).1, Algebra.comp (σ i).2 (ρ i).2)

private theorem compActions_extend {n : Nat} (pos : Bool) (ρ σ : Fin n → Behavior × Behavior)
    (r s t u : Behavior) :
    compActions (extendPair pos ρ r s) (extendPair pos σ t u) =
      if pos then extendPair pos (compActions ρ σ) (Algebra.comp r t) (Algebra.comp u s)
      else extendPair pos (compActions ρ σ) (Algebra.comp t r) (Algebra.comp s u) := by
  cases pos <;> funext i <;> exact Fin.cases rfl (fun _ => rfl) i

/-- Two transports compose below the transport at the composite assignment.
The order reverses at negative polarity. Free pairs can be arbitrary. -/
theorem action_comp_le {n : Nat} (t : Ty n) (ht : t.BindsResult) (pos : Bool)
    (ρ σ : Fin n → Behavior × Behavior) :
    (if pos then Algebra.comp (t.action pos ρ) (t.action pos σ)
      else Algebra.comp (t.action pos σ) (t.action pos ρ)) ≤
      t.action pos (compActions ρ σ) := by
  induction t generalizing pos with
  | var i => cases pos <;> exact le_rfl
  | arr a b iha ihb =>
    cases pos
    · simpa only [Bool.false_eq_true, ite_false, action_arr, Bool.not_false, ite_true,
        Hereditary.arrow_comp] using
        TypeConstruction.arrow_mono (iha ht.1 true ρ σ) (ihb ht.2 false ρ σ)
    · simpa only [ite_true, action_arr, Bool.not_true, Bool.false_eq_true, ite_false, Hereditary.arrow_comp] using
        TypeConstruction.arrow_mono (iha ht.1 false ρ σ) (ihb ht.2 true ρ σ)
  | all b ih =>
    have hj (p : Bool) (v : Fin _ → Behavior × Behavior) (r s : Behavior) (hr : PreservesJoin r) :
        PreservesJoin (app (app (b.pairGenerator p v) r) s) := by
      rw [pairGenerator_apply]
      exact b.action_preservesJoin_of_result ht.1 p _ ht.2 (by cases p <;> exact hr)
    cases pos
    · simp only [Bool.false_eq_true, ite_false, action_all]
      apply Hereditary.aBind_comp_le_of_joinPairs _ _ _ (fun r s _ => hj false σ r s)
      intro r s t u hp _ hq
      simp only [pairGenerator_apply]
      have hi := ih ht.1 false (extendPair false ρ t u) (extendPair false σ r s)
      rw [compActions_extend] at hi
      simp only [Bool.false_eq_true, ite_false] at hi
      exact hi.trans ((pairGenerator_apply b false _ _ _).symm.le.trans
        (aBind_instance_le _ [] (Algebra.admissible_comp hp hq)))
    · simp only [ite_true, action_all]
      apply Hereditary.aBind_comp_le_of_joinPairs _ _ _ (fun r s _ => hj true ρ r s)
      intro r s t u hp _ hq
      simp only [pairGenerator_apply]
      have hi := ih ht.1 true (extendPair true ρ r s) (extendPair true σ t u)
      rw [compActions_extend] at hi
      simp only [ite_true] at hi
      exact hi.trans ((pairGenerator_apply b true _ _ _).symm.le.trans
        (aBind_instance_le _ [] (Algebra.admissible_comp hp hq)))

private theorem identity_le_action {n : Nat} (t : Ty n) (pos : Bool)
    (ρ : Fin n → Behavior × Behavior)
    (hρ : ∀ i, Algebra.denote .identity ≤ (ρ i).1 ∧ Algebra.denote .identity ≤ (ρ i).2) :
    Algebra.denote .identity ≤ t.action pos ρ := by
  induction t generalizing pos with
  | var i =>
    rw [action_var]
    cases pos
    · exact (hρ i).2
    · exact (hρ i).1
  | arr a b iha ihb =>
    rw [action_arr]
    exact identity_le_arrow (iha _ _ hρ) (ihb _ _ hρ)
  | all b ih =>
    rw [action_all]
    let id : Behavior := Algebra.denote .identity
    have he : ∀ i, id ≤ (extendPair pos ρ id id i).1 ∧ id ≤ (extendPair pos ρ id id i).2 := by
      intro i
      refine Fin.cases ?_ hρ i
      cases pos <;> exact ⟨le_rfl, le_rfl⟩
    exact (ih pos _ he).trans ((pairGenerator_apply b pos ρ id id).symm.le.trans
      (aBind_instance_le _ [] Algebra.admissible_identity))

/-- Both actions are closures when the free actions are closures and every
quantifier binds its body's result as specified by BindsResult. -/
theorem isClosure_action {n : Nat} (t : Ty n) (ht : t.BindsResult) (pos : Bool)
    (ρ : Fin n → Behavior × Behavior)
    (hρ : ∀ i, IsClosure (ρ i).1 ∧ IsClosure (ρ i).2) : IsClosure (t.action pos ρ) := by
  have he := t.identity_le_action pos ρ (fun i => ⟨(hρ i).1.identity_le, (hρ i).2.identity_le⟩)
  have hext (x : Behavior) : x ≤ app (t.action pos ρ) x := by
    simpa only [Behavior.identity_apply] using app_mono he (le_refl x)
  apply TypeConstruction.isClosure_of_extensive_idempotent hext
  intro x
  apply le_antisymm _ (hext _)
  have hc : compActions ρ ρ = ρ := by
    funext i
    apply Prod.ext <;> apply ext <;> intro y <;> simp only [compActions, Behavior.comp_apply]
    · exact (hρ i).1.idempotent y
    · exact (hρ i).2.idempotent y
  have hi := t.action_comp_le ht pos ρ ρ
  rw [hc, ite_self] at hi
  simpa only [Behavior.comp_apply] using app_mono hi (le_refl x)

end Ty

namespace PairExamples

/-- With β in scope, the type ∀α. (β → α) → α. -/
def consumer : Ty 1 := .all (.arr (.arr (.var 1) (.var 0)) (.var 0))

/-- The inner quantifier is in an arrow domain and its body refers to β. -/
def rankTwo : Ty 0 := .all (.arr consumer (.var 0))

theorem rankTwo_cast_isClosure : IsClosure (Algebra.denote rankTwo.closedPairCast) := by
  rw [Ty.denote_closedPairCast]
  exact rankTwo.isClosure_action ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, rfl⟩, trivial⟩, rfl⟩ true _
    (fun i => Fin.elim0 i)

/-- Here the inner quantifier's body ends in the outer variable β. -/
def freeResultRankTwo : Ty 0 :=
  .all (.arr (.all (.arr (.var 0) (.var 1))) (.var 0))

/-- The free-result example reduces to the checked closure for a box
whose payload is cast to TOP. -/
theorem freeResultRankTwo_cast_isClosure :
    IsClosure (Algebra.denote freeResultRankTwo.closedPairCast) := by
  let b : Ty 1 := .var 0
  let domain : Ty 1 := .all (.arr (.var 0) (b.rename Fin.succ))
  let body : Ty 1 := .arr domain b
  rw [Ty.denote_closedPairCast, show freeResultRankTwo = body.all from rfl, Ty.action_all]
  have hg : body.pairGenerator true Fin.elim0 = Hereditary.boxOfGen TOP := by
    apply ext
    intro r
    apply ext
    intro s
    rw [Hereditary.boxOfGen_apply, Ty.pairGenerator_apply]
    change arrow (domain.action false (Ty.extendPair true Fin.elim0 r s)) r = _
    rw [show domain = _ from rfl, Ty.action_all_var_arr]
    rfl
  rw [hg]
  apply Hereditary.boxOf_isClosure _
  apply TypeConstruction.isClosure_of_extensive_idempotent
  · intro x
    rw [top_apply]
    exact le_top
  · intro x
    rw [top_apply, top_apply]

/-- Instantiate the argument at β, then supply the identity at β. -/
def eliminate : Tm 0 0 :=
  .tlam (.lam consumer (.app (.tapp (.var 0) (.var 0)) (.lam (.var 0) (.var 0))))

theorem eliminate_typed : HasType Fin.elim0 eliminate rankTwo := by
  apply HasType.tlam
  apply HasType.lam
  exact HasType.app (HasType.tapp (b := .arr (.arr (.var 1) (.var 0)) (.var 0))
    (.var 0) (.var 0)) (.lam (.var 0))

/-- The erasure of eliminate is λg. g I, where I is the identity. -/
def eliminateErased : Behavior :=
  Algebra.denote (Expr.closeFin ((.app (.var 0) (.const .identity) : Expr (Fin 1))).bindFin)

private def twiceBottom : Behavior :=
  ClosedLambda.lam1 (.app (.var 0) (.app (.var 0) (.const .bottom)))

private theorem eliminateErased_apply (g : Behavior) :
    app eliminateErased g = app g (Algebra.denote .identity) := by
  change app (ClosedLambda.lam1 _) g = _
  rw [ClosedLambda.lam1_apply]
  rfl

private theorem twiceBottom_apply (f : Behavior) : app twiceBottom f = app f (app f ⊥) := by
  rw [twiceBottom, ClosedLambda.lam1_apply]
  simp only [Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

/-- A concrete exact pair witnesses failure of fixedness for uncast
erasure at the rank-two type. -/
theorem eliminateErased_not_fixed :
    app (Algebra.denote rankTwo.closedPairCast) eliminateErased ≠ eliminateErased := by
  let id : Behavior := Algebra.denote .identity
  let body : Ty 1 := .arr consumer (.var 0)
  let ρ : Fin 1 → Behavior × Behavior := Ty.extendPair true Fin.elim0 id id
  intro h
  rw [Ty.denote_closedPairCast, show rankTwo = body.all from rfl, Ty.action_all] at h
  have ho := aBind_instance_le (body.pairGenerator true Fin.elim0) [eliminateErased, twiceBottom]
    Algebra.admissible_identity
  simp only [applyList, h] at ho
  -- Take the identity pair for the outer binder and a box for the inner one.
  have ho' : app (app (consumer.action false ρ) twiceBottom) id ≤ ⊥ := by
    simp only [body, Ty.pairGenerator_apply, Ty.action_arr, Ty.action_var, ite_true, Bool.not_true,
      TypeConstruction.arrow_apply, eliminateErased_apply] at ho
    change app id (app (app (consumer.action false ρ) twiceBottom) id) ≤ app twiceBottom id at ho
    simpa only [id, Behavior.identity_apply, twiceBottom_apply] using ho
  let inner : Ty 2 := .arr (.arr (.var 1) (.var 0)) (.var 0)
  have hi := aBind_instance_le (inner.pairGenerator false ρ) [twiceBottom, id]
    continuation_pair_exact.le
  rw [← Ty.action_all, show inner.all = consumer from rfl] at hi
  have hi' := hi.trans ho'
  simp only [applyList, Ty.pairGenerator_apply, inner, Ty.action_arr, Ty.action_var,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
    TypeConstruction.arrow_apply] at hi'
  have hs : app (arrow id continuation) id = continuation := by
    apply ext
    intro x
    rw [TypeConstruction.arrow_apply, Behavior.identity_apply, Behavior.identity_apply]
  change app (evalAt id) (app twiceBottom (app (arrow id continuation) id)) ≤ ⊥ at hi'
  rw [hs, twiceBottom_apply, evalAt_apply, continuation_apply, show app id (app continuation ⊥) = app continuation ⊥ from
    Behavior.identity_apply _] at hi'
  have ht := app_mono hi' (le_refl (TOP : Behavior))
  rw [continuation_apply, top_apply, bot_apply] at ht
  exact not_le_of_gt bot_lt_top ht

/-- Replacing V by identity at the explicitly passed quantifier can
destroy extensivity already for ∀α. α. -/
theorem identity_domain_not_closure :
    ¬ IsClosure (TypeConstruction.dependentArrow (Algebra.denote .identity)
      (Algebra.denote .identity)) := by
  intro h
  have hb := app_mono (h.extensive (TOP : Behavior)) (le_refl (⊥ : Behavior))
  rw [top_apply, TypeConstruction.dependentArrow_apply, Behavior.identity_apply,
    Behavior.identity_apply, bot_apply] at hb
  exact not_le_of_gt bot_lt_top hb

end PairExamples
end Hstar.SystemF
