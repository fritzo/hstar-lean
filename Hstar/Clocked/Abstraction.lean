module

public import Hstar.Head.Specialization
public import Hstar.CostDemand
import Hstar.Constants

/-! Bracket abstraction for raw code templates, with a strictly cheaper
body computation after a successful saturated call. -/

@[expose] public section

namespace Hstar.Observation.HeadExpr

def abstract {n : Nat} : HeadExpr (Fin (n + 1)) → HeadExpr (Fin n)
  | .var i => Fin.cases (.const .ident) (fun j => .app (.const .k) (.var j)) i
  | .const c => .app (.const .k) (.const c)
  | .app f x => .app (.app (.const .s) f.abstract) x.abstract

theorem abstract_no_head {n fuel : Nat} (t : HeadExpr (Fin (n + 1))) (env : Fin n → Code)
    (h : Within fuel (t.abstract.instantiate env) []) : False := by
  cases t with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro h
      cases h
    · intro h
      cases h with
      | app h => cases h
  | const c =>
    cases h with
    | app h => cases h
  | app f x =>
    cases h with
    | app h =>
      cases h with
      | app h => cases h

private theorem unapp_within {fuel : Nat} {f x : Code} {xs : List Code}
    (h : Within fuel (.app f x) xs) : ∃ k < fuel, Within k f (x :: xs) := by
  cases h with
  | app h => exact ⟨_, Nat.lt_succ_self _, h⟩

theorem abstract_head_cost {n : Nat} (t : HeadExpr (Fin (n + 1))) (env : Fin n → Code)
    (x : Code) {fuel : Nat} {xs : List Code}
    (h : Within fuel (t.abstract.instantiate env) (x :: xs)) :
    ∃ k < fuel, Within k (t.instantiate (Fin.cases x env)) xs := by
  suffices pair : ∀ (t : HeadExpr (Fin (n + 1))) (x : Code),
      (∀ {fuel : Nat} {xs : List Code}, Within fuel (t.abstract.instantiate env) (x :: xs) →
        ∃ k < fuel, Within k (t.instantiate (Fin.cases x env)) xs) ∧
      (∀ fuel, CostDemand fuel (.app (t.abstract.instantiate env) x)
        (t.instantiate (Fin.cases x env))) by
    exact (pair t x).1 h
  intro t
  induction t with
  | var i =>
    intro x
    have replay : ∀ {fuel : Nat} {xs : List Code},
        Within fuel ((abstract (.var i)).instantiate env) (x :: xs) →
          ∃ k < fuel, Within k ((.var i : HeadExpr _).instantiate (Fin.cases x env)) xs := by
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        cases h with
        | i h => exact ⟨_, Nat.lt_succ_self _, h⟩
      · intro h
        cases h with
        | app h =>
          cases h with
          | k h => exact ⟨_, by omega, h⟩
    refine ⟨replay, fun fuel => CostDemand.of_observe fuel _ _ ?_⟩
    intro m _ xs ys hs hw
    obtain ⟨j, hj, hw⟩ := unapp_within hw
    obtain ⟨k, hk, hw⟩ := replay hw
    obtain ⟨l, hl, hr⟩ := (CostDemand.refl m _).observe_le (show k ≤ m by omega) hs hw
    exact ⟨l, by omega, hr⟩
  | const c =>
    intro x
    have replay : ∀ {fuel : Nat} {xs : List Code},
        Within fuel ((abstract (.const c)).instantiate env) (x :: xs) →
          ∃ k < fuel, Within k c xs := by
      intro fuel xs h
      cases h with
      | app h =>
        cases h with
        | k h => exact ⟨_, by omega, h⟩
    refine ⟨replay, fun fuel => CostDemand.of_observe fuel _ _ ?_⟩
    intro m _ xs ys hs hw
    obtain ⟨j, hj, hw⟩ := unapp_within hw
    obtain ⟨k, hk, hw⟩ := replay hw
    obtain ⟨l, hl, hr⟩ := (CostDemand.refl m _).observe_le (show k ≤ m by omega) hs hw
    exact ⟨l, by omega, hr⟩
  | app f a hf ha =>
    intro x
    have replay : ∀ {fuel : Nat} {xs : List Code},
        Within fuel ((f.app a).abstract.instantiate env) (x :: xs) →
          ∃ k < fuel, Within k ((f.app a).instantiate (Fin.cases x env)) xs := by
      intro fuel xs h
      cases h with
      | app h =>
        cases h with
        | app h =>
          cases h with
          | s h =>
            obtain ⟨k, hk, hr⟩ := ((hf x).2 _).app ((ha x).2 _) |>.observe (CostDemand.list_refl _ _) h
            exact ⟨k, by omega, hr⟩
    refine ⟨replay, fun fuel => CostDemand.of_observe fuel _ _ ?_⟩
    intro m _ xs ys hs hw
    obtain ⟨j, hj, hw⟩ := unapp_within hw
    obtain ⟨k, hk, hw⟩ := replay hw
    obtain ⟨l, hl, hr⟩ := (CostDemand.refl m _).observe_le (show k ≤ m by omega) hs hw
    exact ⟨l, by omega, hr⟩

/-- Variable substitutions used during replay can insert a code leaf. -/
abbrev Leaf (n : Nat) := Fin n ⊕ Code

def Leaf.expr {n : Nat} : Leaf n → HeadExpr (Fin n) := Sum.elim .var .const

def Leaf.lift {n m : Nat} (σ : Fin n → Leaf m) : Fin (n + 1) → Leaf (m + 1) :=
  Fin.cases (.inl 0) (fun i => (σ i).map Fin.succ id)

theorem abstract_subst {n m : Nat} (t : HeadExpr (Fin (n + 1))) (σ : Fin n → Leaf m) :
    (t.subst (fun i => (Leaf.lift σ i).expr)).abstract =
      t.abstract.subst (fun i => (σ i).expr) := by
  induction t with
  | var i =>
    refine Fin.cases rfl (fun j => ?_) i
    cases h : σ j <;> simp [subst, Leaf.lift, Leaf.expr, abstract, h]
  | const => rfl
  | app f x hf hx =>
    simp only [subst, abstract, hf, hx]

/-- Cost demand for templates with the same variables and application
structure, and related code leaves. -/
inductive TemplateDemand (fuel : Nat) {α : Type} : HeadExpr α → HeadExpr α → Prop where
  | var (i : α) : TemplateDemand fuel (.var i) (.var i)
  | const {c d} : CostDemand fuel c d → TemplateDemand fuel (.const c) (.const d)
  | app {f g x y} : TemplateDemand fuel f g → TemplateDemand fuel x y →
      TemplateDemand fuel (.app f x) (.app g y)

theorem TemplateDemand.instantiate {fuel : Nat} {α : Type} {t u : HeadExpr α}
    (h : TemplateDemand fuel t u) (env : α → Code) :
    CostDemand fuel (t.instantiate env) (u.instantiate env) := by
  induction h with
  | var => exact CostDemand.refl _ _
  | const h => exact h
  | app _ _ hf hx => exact hf.app hx

theorem TemplateDemand.abstract {fuel n : Nat} {t u : HeadExpr (Fin (n + 1))}
    (h : TemplateDemand fuel t u) : TemplateDemand fuel t.abstract u.abstract := by
  induction h with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .const (CostDemand.refl _ _)
    · exact .app (.const (CostDemand.refl _ _)) (.var j)
  | const h => exact .app (.const (CostDemand.refl _ _)) (.const h)
  | app _ _ hf hx => exact .app (.app (.const (CostDemand.refl _ _)) hf) hx

theorem eval_abstract_apply {n : Nat} (t : HeadExpr (Fin (n + 1))) (env : Fin n → Behavior)
    (x : Behavior) : Behavior.app (t.abstract.eval env) x = t.eval (Fin.cases x env) := by
  induction t with
  | var i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change Behavior.app (Behavior.ofCode .ident) x = x
      rw [Behavior.primitive_i_eq, Behavior.identity_apply]
    · exact Behavior.k_apply _ _
  | const c => exact Behavior.k_apply _ _
  | app f x hf hx =>
    change Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .s) _) _) _ = _
    rw [show Behavior.app (Behavior.app (Behavior.app (Behavior.ofCode .s) _) _) _ = _ from
      Algebra.s_apply _ _ _]
    exact congrArg₂ Behavior.app hf hx

end Hstar.Observation.HeadExpr
