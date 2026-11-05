module

public import Hstar.BoundedHead
public import Hstar.Bohm
public import Hstar.FiniteDemand
import Hstar.HeadReadback
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

/-!
# Normal readback for finite demands

Scoped binders and finite joins used to read bounded symbolic exploration
back into Böhm trees. Residual arguments are approximated with a smaller
source-computation index.
-/

@[expose] public section

namespace Hstar

namespace ReadbackScope

def old {m : Nat} : (k : Nat) → Fin m → Fin (m + k)
  | 0, v => v
  | k + 1, v => (old k v).succ

def bound (m : Nat) : (k : Nat) → Fin k → Fin (m + k)
  | 0, v => Fin.elim0 v
  | k + 1, v => Fin.cases 0 (fun i => (bound m k i).succ) v

def extend {α : Type} {m : Nat} : {k : Nat} →
    (Fin m → α) → (Fin k → α) → Fin (m + k) → α
  | 0, env, _args => env
  | _k + 1, env, args => Fin.cases (args 0) (extend env (fun i => args i.succ))

theorem extend_old {α : Type} {m k : Nat} (env : Fin m → α) (args : Fin k → α)
    (v : Fin m) : extend env args (old k v) = env v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (fun i => args i.succ)

theorem extend_bound {α : Type} {m k : Nat} (env : Fin m → α) (args : Fin k → α)
    (v : Fin k) : extend env args (bound m k v) = args v := by
  induction k with
  | zero => exact Fin.elim0 v
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) v
    · rfl
    · exact ih (fun j => args j.succ) i

theorem extend_rel {α β : Type} {m k : Nat} (R : α → β → Prop)
    {env : Fin m → α} {target : Fin m → β} {args : Fin k → α} {rest : Fin k → β}
    (h : ∀ v, R (env v) (target v)) (ha : ∀ v, R (args v) (rest v)) :
    ∀ v, R (extend env args v) (extend target rest v) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro v
    refine Fin.cases (ha 0) (fun i => ?_) v
    exact ih (fun j => ha j.succ) i

theorem extend_map {α β : Type} {m k : Nat} (f : α → β) (env : Fin m → α)
    (args : Fin k → α) :
    (fun v => f (extend env args v)) = extend (fun v => f (env v)) (fun v => f (args v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    refine Fin.cases rfl (fun i => ?_) v
    exact congrFun (ih (fun j => args j.succ)) i

theorem exists_reverse_ofFn {α : Type} {k : Nat} (xs : List α) (hlen : xs.length = k) :
    ∃ args : Fin k → α, (List.ofFn args).reverse = xs := by
  have exists_fn : ∀ {k : Nat} (ys : List α), ys.length = k →
      ∃ args : Fin k → α, List.ofFn args = ys := by
    intro k
    induction k with
    | zero =>
      intro ys hy
      have he : ys = [] := List.length_eq_zero_iff.mp hy
      subst ys
      exact ⟨Fin.elim0, rfl⟩
    | succ k ih =>
      intro ys hy
      cases ys with
      | nil => cases hy
      | cons y ys =>
        obtain ⟨args, ha⟩ := ih ys (Nat.succ.inj hy)
        exact ⟨Fin.cases y args, by
          simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] using congrArg (List.cons y) ha⟩
  obtain ⟨args, ha⟩ := exists_fn (k := k) xs.reverse
    (by simpa only [List.length_reverse] using hlen)
  exact ⟨args, by rw [ha, List.reverse_reverse]⟩

theorem forall₂_reverse_ofFn {α β : Type} {k : Nat} (R : α → β → Prop)
    (args : Fin k → α) (rest : Fin k → β) :
    List.Forall₂ R (List.ofFn args).reverse (List.ofFn rest).reverse ↔
      ∀ v, R (args v) (rest v) := by
  rw [List.forall₂_reverse_iff]
  constructor
  · intro h v
    have he := h.get (by simpa only [List.length_ofFn] using v.isLt)
      (by simpa only [List.length_ofFn] using v.isLt)
    simpa only [List.get_eq_getElem, List.getElem_ofFn] using he
  · intro h
    induction k with
    | zero => exact .nil
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      exact .cons (h 0) (ih (fun i => args i.succ) (fun i => rest i.succ) (fun i => h i.succ))

end ReadbackScope

namespace Observation.HeadExpr

def rename {α β : Type} (f : α → β) : HeadExpr α → HeadExpr β
  | .var v => .var (f v)
  | .const t => .const t
  | .app g x => .app (rename f g) (rename f x)

theorem eval_rename {α β : Type} (f : α → β) (env : β → Behavior) (t : HeadExpr α) :
    (t.rename f).eval env = t.eval (fun v => env (f v)) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f x ihf ihx => exact congrArg₂ Behavior.app ihf ihx

theorem instantiate_rename {α β : Type} (f : α → β) (env : β → Code) (t : HeadExpr α) :
    (t.rename f).instantiate env = t.instantiate (fun v => env (f v)) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f x ihf ihx => exact congrArg₂ Code.app ihf ihx

end Observation.HeadExpr

namespace Bohm

open Observation (Behavior)

def bindMany {m : Nat} : (k : Nat) → Bohm (m + k) → Bohm m
  | 0, t => t
  | k + 1, t => bindMany k (.lam t)

theorem bindMany_apply {m k : Nat} (env : Fin m → Behavior) (args : Fin k → Behavior)
    (t : Bohm (m + k)) :
    Behavior.applyList (denote env (bindMany k t)) (List.ofFn args).reverse =
      denote (ReadbackScope.extend env args) t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.reverse_cons, Behavior.applyList_append]
    change Behavior.app
      (Behavior.applyList (denote env (bindMany k (.lam t)))
        (List.ofFn (fun i => args i.succ)).reverse) (args 0) = _
    rw [ih, denote_lam_apply]
    rfl

theorem bindMany_le {m k : Nat} (env : Fin m → Behavior) (t : Bohm (m + k))
    (f : Behavior) (h : ∀ args : Fin k → Behavior,
      denote (ReadbackScope.extend env args) t ≤ Behavior.applyList f (List.ofFn args).reverse) :
    denote env (bindMany k t) ≤ f := by
  apply Behavior.le_of_applyList_fin k
  intro args
  rw [bindMany_apply]
  exact h args

def joinMany {m : Nat} (xs : List (Bohm m)) : Bohm m := xs.foldr .join .bot

theorem le_joinMany {m : Nat} (env : Fin m → Behavior) {b : Bohm m}
    {xs : List (Bohm m)} (h : b ∈ xs) : denote env b ≤ denote env (joinMany xs) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    change denote env b ≤ denote env (.join x (joinMany xs))
    rw [denote_join]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

theorem joinMany_le {m : Nat} (env : Fin m → Behavior) (xs : List (Bohm m)) (f : Behavior)
    (h : ∀ b ∈ xs, denote env b ≤ f) : denote env (joinMany xs) ≤ f := by
  induction xs with
  | nil => rw [joinMany, List.foldr_nil, denote_bot]; exact _root_.bot_le
  | cons x xs ih =>
    change denote env (.join x (joinMany xs)) ≤ f
    rw [denote_join]
    exact sup_le (h x (List.mem_cons_self))
      (ih (fun b hb => h b (List.mem_cons_of_mem x hb)))

end Bohm

namespace BohmArgs

def ofList {m : Nat} : List (Bohm m) → BohmArgs m
  | [] => .nil
  | x :: xs => .cons x (ofList xs)

theorem toList_ofList {m : Nat} (xs : List (Bohm m)) :
    (ofList xs).toList = xs.map Bohm.toLambda := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x.toLambda) ih

end BohmArgs

namespace LambdaKappa

theorem denote_apps {m : Nat} (env : Fin m → Observation.Behavior) (t : LambdaKappa m)
    (xs : List (LambdaKappa m)) :
    denote env (xs.foldl .app t) =
      Observation.Behavior.applyList (denote env t) (xs.map (denote env)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

end LambdaKappa

namespace Bohm

theorem denote_head_list {m : Nat} (env : Fin m → Observation.Behavior) (v : Fin m)
    (xs : List (Bohm m)) :
    denote env (.head v (BohmArgs.ofList xs)) =
      Observation.Behavior.applyList (env v) (xs.map (denote env)) := by
  change LambdaKappa.denote env (LambdaKappa.head v (BohmArgs.ofList xs).toList) = _
  rw [BohmArgs.toList_ofList, LambdaKappa.head, LambdaKappa.denote_apps]
  simp only [List.map_map, Function.comp_def]
  rfl

end Bohm

namespace Observation

def readbackResult {m : Nat} (read : HeadExpr (Fin m) → Bohm m) : HeadResult (Fin m) → Bohm m
  | .top => .top
  | .var v xs => .head v (BohmArgs.ofList (xs.map read))

def readbackVars (m k : Nat) : List (HeadExpr (Fin (m + k))) :=
  (List.ofFn (fun v : Fin k => HeadExpr.var (ReadbackScope.bound m k v))).reverse

def readbackLayer {m : Nat} (fuel : Nat)
    (read : HeadExpr (Fin (m + 3 * fuel)) → Bohm (m + 3 * fuel))
    (t : HeadExpr (Fin m)) : Bohm m :=
  Bohm.bindMany (3 * fuel) (Bohm.joinMany
    ((headExplore fuel (t.rename (ReadbackScope.old (3 * fuel)))
      (readbackVars m (3 * fuel))).map (readbackResult read)))

def normalReadback : (fuel : Nat) → {m : Nat} → HeadExpr (Fin m) → Bohm m
  | 0, _m, _t => .bot
  | _n + 1, _m, .var v => .head v .nil
  | n + 1, _m, t => .join (normalReadback n t)
      (readbackLayer (n + 1) (normalReadback n) t)

theorem Behavior.applyList_mono₂ {f g : Behavior} (hfg : f ≤ g)
    {xs ys : List Behavior} (h : List.Forall₂ (· ≤ ·) xs ys) :
    Behavior.applyList f xs ≤ Behavior.applyList g ys := by
  induction h generalizing f g with
  | nil => exact hfg
  | cons hx _ ih => exact ih (Behavior.app_mono hfg hx)

theorem readbackResult_le {m : Nat} (read : HeadExpr (Fin m) → Bohm m)
    (h : ∀ t env, (read t).denote env ≤ t.eval env)
    (result : HeadResult (Fin m)) (env : Fin m → Behavior) :
    (readbackResult read result).denote env ≤ result.eval env := by
  cases result with
  | top => change Bohm.denote env .top ≤ ⊤; rw [Bohm.denote_top]
  | var v xs =>
    rw [readbackResult, Bohm.denote_head_list]
    change Behavior.applyList (env v) ((xs.map read).map (Bohm.denote env)) ≤
      Behavior.applyList (env v) (xs.map (HeadExpr.eval env))
    apply Behavior.applyList_mono₂ le_rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (h x env) ih

theorem readbackVars_eval {m k : Nat} (env : Fin m → Behavior) (args : Fin k → Behavior) :
    (readbackVars m k).map (HeadExpr.eval (ReadbackScope.extend env args)) =
      (List.ofFn args).reverse := by
  simp only [readbackVars, List.map_reverse, List.map_ofFn, Function.comp_def, HeadExpr.eval,
    ReadbackScope.extend_bound]

theorem readbackVars_instantiate {m k : Nat} (env : Fin m → Code) (args : Fin k → Code) :
    (readbackVars m k).map (HeadExpr.instantiate (ReadbackScope.extend env args)) =
      (List.ofFn args).reverse := by
  simp only [readbackVars, List.map_reverse, List.map_ofFn, Function.comp_def, HeadExpr.instantiate,
    ReadbackScope.extend_bound]

theorem normalReadback_le (fuel : Nat) : ∀ {m : Nat} (t : HeadExpr (Fin m))
    (env : Fin m → Behavior), (normalReadback fuel t).denote env ≤ t.eval env := by
  induction fuel with
  | zero =>
    intro m t env
    change Bohm.denote env .bot ≤ _
    rw [Bohm.denote_bot]
    exact _root_.bot_le
  | succ n ih =>
    intro m t env
    cases t with
    | var v => exact le_rfl
    | const t =>
      change (Bohm.join (normalReadback n (.const t)) _).denote env ≤ _
      rw [Bohm.denote_join]
      refine sup_le (ih (.const t) env) ?_
      apply Bohm.bindMany_le
      intro args
      apply Bohm.joinMany_le
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      refine (readbackResult_le _ ih r _).trans ?_
      have he := (headExplore.sound (n + 1) _ _ r hr).sound
        (ReadbackScope.extend env args)
      rw [HeadExpr.evalStack, readbackVars_eval, HeadExpr.eval_rename] at he
      simpa only [ReadbackScope.extend_old, HeadExpr.eval] using he
    | app f x =>
      change (Bohm.join (normalReadback n (.app f x)) _).denote env ≤ _
      rw [Bohm.denote_join]
      refine sup_le (ih (.app f x) env) ?_
      apply Bohm.bindMany_le
      intro args
      apply Bohm.joinMany_le
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      refine (readbackResult_le _ ih r _).trans ?_
      have he := (headExplore.sound (n + 1) _ _ r hr).sound
        (ReadbackScope.extend env args)
      rw [HeadExpr.evalStack, readbackVars_eval, HeadExpr.eval_rename] at he
      simpa only [ReadbackScope.extend_old] using he

theorem readbackResult_observe {m n : Nat} (read : HeadExpr (Fin m) → Bohm m)
    {env : Fin m → Code} {target : Fin m → Behavior}
    (hread : ∀ t, Demand n (t.instantiate env) ((read t).denote target))
    (henv : ∀ v, Demand n (env v) (target v))
    (result : HeadResult (Fin m)) {cost : Nat} (hcost : cost ≤ n)
    {xs : List Code} {ys : List Behavior} (hargs : List.Forall₂ (Demand n) xs ys)
    (hw : Within cost (result.head env) (result.stack env ++ xs)) :
    Behavior.applyList ((readbackResult read result).denote target) ys = ⊤ := by
  cases result with
  | top => rw [readbackResult, Bohm.denote_top, Behavior.applyList_top]
  | var v args =>
    rw [readbackResult, Bohm.denote_head_list, ← Behavior.applyList_append]
    apply (henv v).observe_le hcost ?_ hw
    apply List.rel_append ?_ hargs
    clear hw
    induction args with
    | nil => exact .nil
    | cons x args ih => exact .cons (hread x) ih

/-- One normal head layer retains a bounded trace on a full symbolic prefix. -/
theorem readbackLayer_observe {m n : Nat} (t : HeadExpr (Fin m))
    (ht : ∀ v, t ≠ .var v)
    (read : HeadExpr (Fin (m + 3 * (n + 1))) → Bohm (m + 3 * (n + 1)))
    (hread : ∀ (env : Fin (m + 3 * (n + 1)) → Code)
      (target : Fin (m + 3 * (n + 1)) → Behavior),
      (∀ v, Demand n (env v) (target v)) →
        ∀ u, Demand n (u.instantiate env) ((read u).denote target))
    {env : Fin m → Code} {target : Fin m → Behavior}
    (henv : ∀ v, Demand (n + 1) (env v) (target v))
    {args : Fin (3 * (n + 1)) → Code} {rest : Fin (3 * (n + 1)) → Behavior}
    (ha : ∀ v, Demand n (args v) (rest v))
    {xs : List Code} {ys : List Behavior} (hargs : List.Forall₂ (Demand n) xs ys)
    (hw : Within (n + 1) (t.instantiate env) ((List.ofFn args).reverse ++ xs)) :
    Behavior.applyList ((readbackLayer (n + 1) read t).denote target)
      ((List.ofFn rest).reverse ++ ys) = ⊤ := by
  let source := ReadbackScope.extend env args
  let dest := ReadbackScope.extend target rest
  have hrel : ∀ v, Demand n (source v) (dest v) :=
    ReadbackScope.extend_rel (Demand n) (fun v => (henv v).down) ha
  have hsource : (t.rename (ReadbackScope.old (3 * (n + 1)))).instantiate source =
      t.instantiate env := by
    rw [HeadExpr.instantiate_rename]
    simp only [source, ReadbackScope.extend_old]
  have hs : Within (n + 1)
      ((t.rename (ReadbackScope.old (3 * (n + 1)))).instantiate source)
      ((readbackVars m (3 * (n + 1))).map (HeadExpr.instantiate source) ++ xs) := by
    rw [hsource, readbackVars_instantiate]
    exact hw
  have hlen : 3 * (n + 1) ≤ (readbackVars m (3 * (n + 1))).length := by
    simp only [readbackVars, List.length_reverse, List.length_ofFn, le_refl]
  obtain ⟨result, cost, hr, hc, _hle, progress⟩ :=
    headExplore.captures source (n + 1) _ _ xs hlen hs
  have hbranch : Behavior.applyList ((readbackResult read result).denote dest) ys = ⊤ := by
    cases result with
    | top => rw [readbackResult, Bohm.denote_top, Behavior.applyList_top]
    | var v rs =>
      have hcost : cost ≤ n := by
        rcases progress with h | h | ⟨v, hv⟩
        · omega
        · cases h
        · cases t with
          | var w => exact (ht w rfl).elim
          | const t => cases hv
          | app f x => cases hv
      exact readbackResult_observe read (hread source dest hrel) hrel
        (.var v rs) hcost hargs hc
  change Behavior.applyList (Bohm.denote target (Bohm.bindMany _ _))
    ((List.ofFn rest).reverse ++ ys) = ⊤
  rw [Behavior.applyList_append, Bohm.bindMany_apply]
  apply _root_.le_top.antisymm
  rw [← hbranch]
  apply Behavior.applyList_mono
  exact Bohm.le_joinMany dest (List.mem_map.mpr ⟨result, hr, rfl⟩)

/-- Normal readback satisfies every finite demand at its source index. -/
theorem normalReadback_demand (fuel : Nat) : ∀ {m : Nat} (t : HeadExpr (Fin m))
    (env : Fin m → Code) (target : Fin m → Behavior),
    (∀ v, Demand fuel (env v) (target v)) →
      Demand fuel (t.instantiate env) ((normalReadback fuel t).denote target) := by
  induction fuel with
  | zero => intro m t env target h; trivial
  | succ n ih =>
    intro m t env target henv
    have nonvar (t : HeadExpr (Fin m)) (ht : ∀ v, t ≠ .var v)
        (heq : normalReadback (n + 1) t =
          .join (normalReadback n t) (readbackLayer (n + 1) (normalReadback n) t)) :
        Demand (n + 1) (t.instantiate env) ((normalReadback (n + 1) t).denote target) := by
      rw [heq, Bohm.denote_join]
      refine ⟨(ih t env target (fun v => (henv v).down)).mono le_sup_left, ?_⟩
      intro xs ys hs hw
      have htop : Behavior.applyList
          ((readbackLayer (n + 1) (normalReadback n) t).denote target) ys = ⊤ := by
        apply Demand.top_of_full_prefix (n := n + 1) (3 * (n + 1)) ?_ hs hw
        intro as bs tail rest hlen hab htail htrace
        obtain ⟨args, ha⟩ := ReadbackScope.exists_reverse_ofFn as hlen
        obtain ⟨other, hb⟩ := ReadbackScope.exists_reverse_ofFn bs (hab.length_eq.symm.trans hlen)
        rw [← ha] at htrace
        rw [← ha, ← hb] at hab
        rw [← hb]
        exact readbackLayer_observe t ht (normalReadback n)
          (fun env target h u => ih u env target h) henv
          ((ReadbackScope.forall₂_reverse_ofFn (Demand n) args other).mp hab) htail htrace
      apply _root_.le_top.antisymm
      rw [← htop]
      exact Behavior.applyList_mono le_sup_right ys
    cases t with
    | var v => exact henv v
    | const t => exact nonvar (.const t) (fun _ h => by cases h) rfl
    | app f x => exact nonvar (.app f x) (fun _ h => by cases h) rfl

end Observation
end Hstar
