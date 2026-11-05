module

public import Hstar.PolynomialShape
public import Hstar.HeadReadback
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.ArgumentMasks
import Hstar.BohmStrictness
import Hstar.EtaProjections

/-! A common cast interface for finite Church polynomial signatures. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

namespace Polynomial

def post (n : Nat) (s : Behavior) : Behavior :=
  Nat.rec s (fun _ r => app (Algebra.denote .b) r) n

theorem post_apply (n : Nat) (s f : Behavior) (xs : List Behavior) (h : xs.length = n) :
    applyList (app (post n s) f) xs = app s (applyList f xs) := by
  induction n generalizing f xs with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp h
    subst xs
    rfl
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      change applyList (app (app (app (Algebra.denote .b) (post n s)) f) x) xs = _
      have he : app (app (app (Algebra.denote .b) (post n s)) f) x = app (post n s) (app f x) :=
        Algebra.b_apply _ _ _
      rw [he, ih _ xs (Nat.succ.inj h)]
      rfl

theorem post_identity (n : Nat) (f : Behavior) : app (post n (Algebra.denote .identity)) f = f := by
  apply le_antisymm <;> apply le_of_applyList_fin n <;> intro env <;>
    rw [post_apply n _ f _ (by simp), Observation.Behavior.identity_apply]

theorem post_top (n : Nat) (f : Behavior) : app (post n ⊤) f = ⊤ := by
  apply ext
  intro x
  have he : app (post n ⊤) f = ⊤ := by
    apply le_antisymm _root_.le_top
    apply le_of_applyList_fin n
    intro env
    rw [post_apply n _ f _ (by simp), top_apply, applyList_top]
  rw [he]

def handlers {m : Nat} (arity : Fin m → Nat) (s : Behavior) (env : Fin m → Behavior) : Fin m → Behavior :=
  fun i => app (post (arity i) s) (env i)

def Natural {m : Nat} (arity : Fin m → Nat) (f : Behavior) : Prop :=
  ∀ s env, applyList f (List.ofFn (handlers arity s env)).reverse ≤
    app s (applyList f (List.ofFn env).reverse)

theorem Natural.bot {m : Nat} (arity : Fin m → Nat) : Natural arity ⊥ := by
  intro s env
  rw [applyList_bot]
  exact _root_.bot_le

theorem Natural.sup {m : Nat} {arity : Fin m → Nat} {f g : Behavior}
    (hf : Natural arity f) (hg : Natural arity g) : Natural arity (f ⊔ g) := by
  intro s env
  rw [applyList_sup, applyList_sup]
  exact sup_le ((hf s env).trans (app_mono le_rfl le_sup_left))
    ((hg s env).trans (app_mono le_rfl le_sup_right))

/-- Finite joins of actual constructors. The evaluation equation retains the
payloads and handler tag, beyond the weaker naturality property. -/
inductive ConstructorJoin {m : Nat} (arity : Fin m → Nat) : Behavior → Prop
  | bot : ConstructorJoin arity ⊥
  | head {v : Behavior} (i : Fin m) (xs : List Behavior) (hlen : xs.length = arity i)
      (heval : ∀ env : Fin m → Behavior,
        applyList v (List.ofFn env).reverse = applyList (env i) xs) : ConstructorJoin arity v
  | sup {v w : Behavior} : ConstructorJoin arity v → ConstructorJoin arity w →
      ConstructorJoin arity (v ⊔ w)

structure Cast {m : Nat} (arity : Fin m → Nat) where
  raw : Behavior
  transport : Behavior → Behavior → Behavior
  transport_apply : ∀ r s f env,
    applyList (app (transport r s) f) (List.ofFn env).reverse =
      app r (applyList f (List.ofFn (handlers arity s env)).reverse)
  head_le_iff : ∀ f xs z, applyList (app raw f) xs ≤ z ↔
    ∀ r s, Algebra.Admissible r s → applyList (app (transport r s) f) xs ≤ z

namespace Cast

variable {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)

theorem le_iff (f z : Behavior) : app cast.raw f ≤ z ↔
    ∀ r s, Algebra.Admissible r s → app (cast.transport r s) f ≤ z :=
  cast.head_le_iff f [] z

theorem transport_le {r s : Behavior} (h : Algebra.Admissible r s) (f : Behavior) :
    app (cast.transport r s) f ≤ app cast.raw f := (cast.le_iff f _).mp le_rfl r s h

theorem extensive (f : Behavior) : f ≤ app cast.raw f := by
  have he : app (cast.transport (Algebra.denote .identity) (Algebra.denote .identity)) f = f := by
    apply le_antisymm <;> apply le_of_applyList_fin m <;> intro env <;>
      rw [cast.transport_apply, Observation.Behavior.identity_apply]
    all_goals
      have hh : handlers arity (Algebra.denote .identity) env = env := by
        funext i
        exact post_identity _ _
      rw [hh]
  have hb := cast.transport_le Algebra.admissible_identity f
  rwa [he] at hb

theorem fixed_of_natural {f : Behavior} (hf : Natural arity f) : app cast.raw f = f := by
  apply le_antisymm ?_ (cast.extensive f)
  apply (cast.le_iff f f).mpr
  intro r s hadm
  apply le_of_applyList_fin m
  intro env
  rw [cast.transport_apply]
  exact (app_mono le_rfl (hf s env)).trans ((Algebra.admissible_iff r s).mp hadm _)

end Cast

/-- Substitution of open compiled expressions, with no new semantic primitive. -/
def substExpr {α β : Type} (σ : α → Expr β) : Expr α → Expr β
  | .var i => σ i
  | .const t => .const t
  | .app f x => .app (substExpr σ f) (substExpr σ x)

theorem eval_substExpr {α β : Type} (σ : α → Expr β) (e : Expr α) (env : β → Behavior) :
    Algebra.eval env (substExpr σ e) = Algebra.eval (fun i => Algebra.eval env (σ i)) e := by
  induction e with
  | var => rfl
  | const => rfl
  | app f x hf hx => exact congrArg₂ Algebra.app hf hx

def postExpr {α : Type} (n : Nat) (s : Expr α) : Expr α :=
  Nat.rec s (fun _ r => .app (.const .b) r) n

theorem eval_postExpr {α : Type} (n : Nat) (s : Expr α) (env : α → Behavior) :
    Algebra.eval env (postExpr n s) = post n (Algebra.eval env s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (app (Algebra.denote .b)) ih

def constantTerm : Nat → Term
  | 0 => .identity
  | k + 1 => .comp .k (constantTerm k)

theorem constantTerm_apply (k : Nat) (x : Behavior) :
    app (Algebra.denote (constantTerm k)) x = constant k x := by
  induction k with
  | zero => exact Observation.Behavior.identity_apply x
  | succ k ih =>
    change app (Algebra.comp (Algebra.denote .k) (Algebra.denote (constantTerm k))) x = _
    rw [Observation.Behavior.comp_apply, ih]
    simp only [constant, Function.iterate_succ_apply', raise]

/-- The exact section used after a finite stack of answer binders. -/
def paddedSection (k : Nat) (s : Behavior) : Behavior := Algebra.comp (Algebra.denote (constantTerm k)) s

theorem paddedSection_apply (k : Nat) (s x : Behavior) : app (paddedSection k s) x = constant k (app s x) := by
  rw [paddedSection, Observation.Behavior.comp_apply, constantTerm_apply]

theorem paddedSection_top (k : Nat) : paddedSection k ⊤ = ⊤ := by
  apply ext
  intro x
  rw [paddedSection_apply, top_apply, constant_top]

def payloadSectionExpr {m : Nat} (arity : Fin m → Nat) (k : Nat) : Fin (m + k) → Expr (Fin (m + 1)) :=
  ReadbackScope.extend
    (fun i => .app (postExpr (arity i)
      (.app (.app (.const .b) (.const (constantTerm k))) (.var (Fin.last m)))) (.var i.castSucc))
    (fun _ => .const .top)

def payloadTerm {m k : Nat} (arity : Fin m → Nat) (i : Fin m) (bs : List (Bohm (m + k))) : Term :=
  ((bs.map (fun b => substExpr (payloadSectionExpr arity k) b.toLambda.toExpr)).foldl Expr.app
    (.var i.castSucc)).abstractAll

theorem payloadSectionExpr_eval {m : Nat} (arity : Fin m → Nat) (k : Nat)
    (env : Fin m → Behavior) (s : Behavior) :
    (fun v => Algebra.eval (Fin.snoc env s) (payloadSectionExpr arity k v)) =
      ReadbackScope.extend (handlers arity (paddedSection k s) env) (fun _ => ⊤) := by
  unfold payloadSectionExpr
  rw [ReadbackScope.extend_map]
  congr 1
  · funext i
    simp only [Algebra.eval, eval_postExpr, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  · simp only [Algebra.eval, denote_top]

theorem payloadTerm_apply {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : List (Bohm (m + k))) (s : Behavior) (env : Fin m → Behavior) :
    applyList (app (Algebra.denote (payloadTerm arity i bs)) s) (List.ofFn env).reverse =
      applyList (env i) (bs.map (Bohm.denote
        (ReadbackScope.extend (handlers arity (paddedSection k s) env) (fun _ => ⊤)))) := by
  change _ = applyList (env i) (bs.map (fun b => Algebra.eval
    (ReadbackScope.extend (handlers arity (paddedSection k s) env) (fun _ : Fin k => ⊤)) b.toLambda.toExpr))
  have he := Expr.abstractAll_apply
    ((bs.map (fun b => substExpr (payloadSectionExpr arity k) b.toLambda.toExpr)).foldl Expr.app
      (.var i.castSucc)) (Fin.snoc env s)
  rw [reverse_ofFn_snoc, applyList, Expr.eval_foldl_app] at he
  simpa only [payloadTerm, Algebra.eval, Fin.snoc_castSucc, List.map_map, Function.comp_def,
    eval_substExpr, payloadSectionExpr_eval, Bohm.denote, LambdaKappa.denote] using he

theorem payloadTerm_top {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : List (Bohm (m + k))) (env : Fin m → Behavior) :
    applyList (app (Algebra.denote (payloadTerm arity i bs)) ⊤) (List.ofFn env).reverse =
      applyList (env i) (bs.map (Bohm.denote (fun _ => ⊤))) := by
  rw [payloadTerm_apply, paddedSection_top]
  have hh : handlers arity ⊤ env = fun _ => ⊤ := by
    funext j
    exact post_top _ _
  rw [hh]
  have he : ReadbackScope.extend (fun _ : Fin m => (⊤ : Behavior)) (fun _ : Fin k => ⊤) = fun _ => ⊤ := by
    clear bs
    induction k with
    | zero => rfl
    | succ k ih =>
      funext v
      exact Fin.cases rfl (fun j => congrFun ih j) v
  rw [he]

theorem payloadTerm_natural {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : List (Bohm (m + k))) (h : bs.length = arity i) :
    Natural arity (app (Algebra.denote (payloadTerm arity i bs)) ⊤) := by
  intro s env
  rw [payloadTerm_top, payloadTerm_top]
  exact (post_apply (arity i) s (env i) _ (by simpa only [List.length_map] using h)).le

end Polynomial
end Hstar
