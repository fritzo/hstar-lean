module

public import Hstar.ClockedAbstraction
public import Hstar.GenericABindScoped
public import Hstar.GenericABindFiniteChoice

/-! Projections of scoped terms into raw code templates. Substitution
freezes a closed argument at its current code, so bracket abstraction
does not recompile that argument under the remaining lambdas. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.HeadExpr (Leaf TemplateDemand)
open Observation.Behavior

abbrev CodeAssignment := Atom → Code

private theorem rename_eq_subst {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) :
    t.rename ρ = t.subst (fun i => .var (ρ i)) := by
  have lift_eq {a b : Nat} (σ : Fin a → Fin b) :
      Expr.liftSub (fun i => .var (σ i)) = fun i => .var (Expr.liftRen σ i) :=
    funext (fun i => Fin.cases rfl (fun _ => rfl) i)
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => simp only [Expr.rename, Expr.subst, hf, hx]
  | join _ _ hf hx => simp only [Expr.rename, Expr.subst, hf, hx]
  | lam _ ih => simp only [Expr.rename, Expr.subst, ih, lift_eq]
  | bind _ ih => simp only [Expr.rename, Expr.subst, ih, lift_eq]

theorem Expr.rename_closed {n m : Nat} (t : Expr 0) (ρ : Fin n → Fin m) :
    (t.rename Fin.elim0).rename ρ = t.rename Fin.elim0 := by
  rw [rename_eq_subst _ ρ, Expr.subst_after_rename, rename_eq_subst t]
  congr 1
  funext i
  exact Fin.elim0 i

@[simp] theorem Expr.rename_closed_zero (t : Expr 0) : t.rename (Fin.elim0 : Fin 0 → Fin 0) = t := by
  rw [rename_eq_subst]
  convert t.subst_identity using 2

theorem Expr.subst_closed {n m : Nat} (t : Expr 0) (σ : Fin n → Expr m) :
    (t.rename Fin.elim0).subst σ = t.rename Fin.elim0 := by
  rw [Expr.subst_after_rename, rename_eq_subst t]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem round_rename {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) (ns : List Nat) :
    (t.rename ρ).round ns = (t.round ns).rename ρ := by
  induction t generalizing m with
  | var | code => rfl
  | atom a =>
    cases a with
    | rigid a => by_cases h : a ∈ ns <;> simp [Expr.round, Expr.rename, h]
    | sec | retract => rfl
  | app _ _ hf hx => simp only [Expr.rename, Expr.round, hf, hx]
  | join _ _ hf hx => simp only [Expr.rename, Expr.round, hf, hx]
  | lam _ ih => simp only [Expr.rename, Expr.round, ih]
  | bind _ ih => simp only [Expr.rename, Expr.round, ih]

def pairChoiceCode (ps : List PairChoice) : Code := .ofTerm (PairChoice.joinTerm ps)

inductive CodeProjection (ps : List PairChoice) (env : CodeAssignment) :
    {n : Nat} → Expr n → HeadExpr (Fin n) → Prop where
  | var {n} (i : Fin n) : CodeProjection ps env (.var i) (.var i)
  | code {n} (c : Code) : CodeProjection ps env (.code (n := n) c) (.const c)
  | atom {n} (a : Atom) : CodeProjection ps env (.atom (n := n) a) (.const (env a))
  | constructorCode (n : Nat) : CodeProjection ps env
      (genericA.rename (Fin.elim0 : Fin 0 → Fin n)) (.const (pairChoiceCode ps))
  | app {n} {f x : Expr n} {c d} : CodeProjection ps env f c → CodeProjection ps env x d →
      CodeProjection ps env (.app f x) (.app c d)
  | join {n} {f x : Expr n} {c d} : CodeProjection ps env f c → CodeProjection ps env x d →
      CodeProjection ps env (.join f x) (.app (.app (.const .j) c) d)
  | lam {n} {t : Expr (n + 1)} {c} : CodeProjection ps env t c →
      CodeProjection ps env t.lam c.abstract
  | bind {n} {t : Expr (n + 2)} {c} : CodeProjection ps env t c →
      CodeProjection ps env t.bind (.app (.const (pairChoiceCode ps)) c.abstract.abstract)
  | frozen {n} {t : Expr 0} {c} : CodeProjection ps env t c →
      CodeProjection ps env (t.rename (Fin.elim0 : Fin 0 → Fin n)) (.const (c.instantiate Fin.elim0))

namespace CodeProjection

private theorem liftRen_leaf {n m : Nat} (ρ : Fin n → Fin m) :
    Leaf.lift (fun i => .inl (ρ i)) = fun i => .inl (Expr.liftRen ρ i) :=
  funext (fun i => Fin.cases rfl (fun _ => rfl) i)

theorem rename {ps : List PairChoice} {env : CodeAssignment} {n m : Nat}
    {t : Expr n} {c : HeadExpr (Fin n)} (h : CodeProjection ps env t c) (ρ : Fin n → Fin m) :
    CodeProjection ps env (t.rename ρ) (c.subst (fun i => .var (ρ i))) := by
  induction h generalizing m with
  | var i => exact .var _
  | code c => exact .code c
  | atom a => exact .atom a
  | constructorCode n => simpa only [Expr.rename_closed, HeadExpr.subst] using constructorCode (ps := ps) (env := env) m
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | join _ _ hf hx => exact .join (hf ρ) (hx ρ)
  | @lam n t c ht ih =>
    have he := HeadExpr.abstract_subst c (fun i => .inl (ρ i))
    rw [liftRen_leaf] at he
    exact he ▸ .lam (ih (Expr.liftRen ρ))
  | @bind n t c ht ih =>
    have he := HeadExpr.abstract_subst c.abstract (fun i => .inl (ρ i))
    have he' := HeadExpr.abstract_subst c (fun i => .inl (Expr.liftRen ρ i))
    rw [liftRen_leaf] at he he'
    simp only [Leaf.expr, Sum.elim_inl] at he he'
    change CodeProjection ps env _ (.app (.const _) (c.abstract.abstract.subst _))
    rw [← he, ← he']
    exact .bind (ih (Expr.liftRen (Expr.liftRen ρ)))
  | frozen ht _ =>
    rw [Expr.rename_closed]
    exact .frozen ht

private theorem liftSub_project {ps : List PairChoice} {env : CodeAssignment} {n m : Nat}
    {σ : Fin n → Expr m} {τ : Fin n → Leaf m}
    (h : ∀ i, CodeProjection ps env (σ i) (τ i).expr) (i : Fin (n + 1)) :
    CodeProjection ps env (Expr.liftSub σ i) (Leaf.lift τ i).expr := by
  refine Fin.cases (.var 0) (fun j => ?_) i
  have hj := (h j).rename (Fin.succ : Fin m → Fin (m + 1))
  cases he : τ j <;>
    simpa only [Expr.liftSub, Leaf.lift, Fin.cases_succ, he, Sum.map, Leaf.expr, Sum.elim, Function.comp_apply, id_eq,
      HeadExpr.subst] using hj

theorem subst {ps : List PairChoice} {env : CodeAssignment} {n m : Nat}
    {t : Expr n} {c : HeadExpr (Fin n)} (h : CodeProjection ps env t c)
    (σ : Fin n → Expr m) (τ : Fin n → Leaf m)
    (hs : ∀ i, CodeProjection ps env (σ i) (τ i).expr) :
    CodeProjection ps env (t.subst σ) (c.subst (fun i => (τ i).expr)) := by
  induction h generalizing m with
  | var i => exact hs i
  | code c => exact .code c
  | atom a => exact .atom a
  | constructorCode n =>
    simpa only [Expr.subst_closed, HeadExpr.subst] using constructorCode (ps := ps) (env := env) m
  | app _ _ hf hx => exact .app (hf σ τ hs) (hx σ τ hs)
  | join _ _ hf hx => exact .join (hf σ τ hs) (hx σ τ hs)
  | lam ht ih =>
    rw [← HeadExpr.abstract_subst]
    exact .lam (ih (Expr.liftSub σ) (Leaf.lift τ) (liftSub_project hs))
  | @bind n t c ht ih =>
    change CodeProjection ps env _ (.app (.const _) (c.abstract.abstract.subst _))
    rw [← HeadExpr.abstract_subst, ← HeadExpr.abstract_subst]
    exact .bind (ih _ _ (liftSub_project (liftSub_project hs)))
  | frozen ht _ =>
    rw [Expr.subst_closed]
    exact .frozen ht

theorem change {ps : List PairChoice} {env env' : CodeAssignment}
    {n : Nat} {t : Expr n} {c : HeadExpr (Fin n)} (h : CodeProjection ps env t c) {next : Nat}
    (ht : LiveAt next t) (agree : ∀ a, a.index < next → env' a = env a) :
    CodeProjection ps env' t c := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom a =>
    cases ht with
    | atom _ ha => rw [← agree a ha]; exact .atom a
  | constructorCode n => exact .constructorCode n
  | app _ _ hf hx =>
    cases ht with
    | app htf htx => exact .app (hf htf) (hx htx)
  | join _ _ hf hx =>
    cases ht with
    | join htf htx => exact .join (hf htf) (hx htx)
  | lam _ ih =>
    cases ht with
    | lam ht => exact .lam (ih ht)
  | bind _ ih =>
    cases ht with
    | bind ht => exact .bind (ih ht)
  | @frozen n t c htold ih =>
    have hu : LiveAt next t := by
      have hq := ht.rename (fun _ => (0 : Fin 1))
      have hq' := hq.subst (fun _ => .code (n := 0) .top) (fun _ => .code _)
      rwa [Expr.rename_closed, Expr.subst_closed, Expr.rename_closed_zero] at hq'
    exact .frozen (ih hu)

theorem round {ps : List PairChoice} {env : CodeAssignment}
    {n : Nat} {t : Expr n} {c : HeadExpr (Fin n)} (h : CodeProjection ps env t c)
    (ns : List Nat) (fuel : Nat) :
    ∃ d, CodeProjection ps env (t.round ns) d ∧ TemplateDemand fuel c d := by
  induction h with
  | var i => exact ⟨_, .var i, .var i⟩
  | code c => exact ⟨_, .code c, .const (CostDemand.refl _ _)⟩
  | atom a =>
    cases a with
    | rigid a =>
      by_cases ha : a ∈ ns
      · exact ⟨.const .top, by simp only [Expr.round, ha, ite_true]; exact .code _, .const (CostDemand.top _ _)⟩
      · exact ⟨_, by simp only [Expr.round, ha, ite_false]; exact .atom _, .const (CostDemand.refl _ _)⟩
    | retract | sec => exact ⟨_, .atom _, .const (CostDemand.refl _ _)⟩
  | constructorCode n => exact ⟨_, .constructorCode n, .const (CostDemand.refl _ _)⟩
  | app _ _ hf hx =>
    obtain ⟨f, hpf, hcf⟩ := hf
    obtain ⟨x, hpx, hcx⟩ := hx
    exact ⟨_, .app hpf hpx, .app hcf hcx⟩
  | join _ _ hf hx =>
    obtain ⟨f, hpf, hcf⟩ := hf
    obtain ⟨x, hpx, hcx⟩ := hx
    exact ⟨_, .join hpf hpx, .app (.app (.const (CostDemand.refl _ _)) hcf) hcx⟩
  | lam _ ih =>
    obtain ⟨b, hp, hc⟩ := ih
    exact ⟨_, .lam hp, hc.abstract⟩
  | bind _ ih =>
    obtain ⟨b, hp, hc⟩ := ih
    exact ⟨_, .bind hp, .app (.const (CostDemand.refl _ _)) hc.abstract.abstract⟩
  | frozen _ ih =>
    obtain ⟨b, hp, hc⟩ := ih
    exact ⟨_, by rw [round_rename]; exact .frozen hp, .const (hc.instantiate Fin.elim0)⟩

end CodeProjection
end Hstar.GenericABind
