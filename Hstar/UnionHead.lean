module

import Mathlib.Data.Nat.Basic
public import Hstar.Head.Exposure

/-! The head machine can choose a concrete payload from a set without
charging a combinator step. Only the choice is free. Evaluation of the
chosen payload and of every enclosing concrete combinator keeps its cost. -/

@[expose] public section

namespace Hstar.Observation

inductive UnionCode where
  | code : Code → UnionCode
  | app : UnionCode → UnionCode → UnionCode
  | choice : Set Code → UnionCode

inductive WithinUnion : Nat → UnionCode → List UnionCode → Prop where
  | top (args) : WithinUnion 1 (.code .top) args
  | app {n f x args} : WithinUnion n f (x :: args) →
      WithinUnion (n + 1) (.app f x) args
  | codeApp {n f x args} : WithinUnion n (.code f) (.code x :: args) →
      WithinUnion (n + 1) (.code (.app f x)) args
  | s {n f g x args} : WithinUnion n (.app (.app f x) (.app g x)) args →
      WithinUnion (n + 1) (.code .s) (f :: g :: x :: args)
  | k {n x y args} : WithinUnion n x args → WithinUnion (n + 1) (.code .k) (x :: y :: args)
  | i {n x args} : WithinUnion n x args → WithinUnion (n + 1) (.code .ident) (x :: args)
  | b {n f g x args} : WithinUnion n (.app f (.app g x)) args →
      WithinUnion (n + 1) (.code .compose) (f :: g :: x :: args)
  | w {n f x args} : WithinUnion n (.app (.app f x) x) args →
      WithinUnion (n + 1) (.code .copy) (f :: x :: args)
  | jLeft {n x y args} : WithinUnion n x args →
      WithinUnion (n + 1) (.code .j) (x :: y :: args)
  | jRight {n x y args} : WithinUnion n y args →
      WithinUnion (n + 1) (.code .j) (x :: y :: args)
  | choose {n codes p args} : p ∈ codes → WithinUnion n (.code p) args →
      WithinUnion n (.choice codes) args

theorem WithinUnion.cost_pos {n t args} (h : WithinUnion n t args) : 0 < n := by
  induction h <;> omega

def HeadExpr.instantiateUnion {α : Type} (env : α → UnionCode) : HeadExpr α → UnionCode
  | .var a => env a
  | .const c => .code c
  | .app f x => .app (f.instantiateUnion env) (x.instantiateUnion env)

def HeadResult.unionHead {α : Type} (env : α → UnionCode) : HeadResult α → UnionCode
  | .top => .code .top
  | .var a _ => env a

def HeadResult.unionStack {α : Type} (env : α → UnionCode) : HeadResult α → List UnionCode
  | .top => []
  | .var _ args => args.map (HeadExpr.instantiateUnion env)

namespace HeadExposure

def ReplaysUnion {α : Type} (env : α → UnionCode) (t : HeadExpr α) (args : List (HeadExpr α))
    (fuel : Nat) : Prop :=
  ∃ (result : HeadResult α) (cost : Nat), HeadExposure t args result ∧
    WithinUnion cost (result.unionHead env) (result.unionStack env) ∧ cost ≤ fuel ∧
      (cost < fuel ∨ result = .top ∨ ∃ v, t = .var v)

theorem replay_union {α : Type} (env : α → UnionCode) (fuel : Nat) :
    ∀ (t : HeadExpr α) (args : List (HeadExpr α)),
      WithinUnion fuel (t.instantiateUnion env) (args.map (HeadExpr.instantiateUnion env)) →
        ReplaysUnion env t args fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t args h
    have advance {m : Nat} (hm : m < fuel) (u : HeadExpr α) (xs : List (HeadExpr α))
        (hh : WithinUnion m (u.instantiateUnion env) (xs.map (HeadExpr.instantiateUnion env)))
        (wrap : ∀ result, HeadExposure u xs result → HeadExposure t args result) :
        ReplaysUnion env t args fuel := by
      obtain ⟨result, cost, hr, hw, hcost, _⟩ := ih m hm u xs hh
      exact ⟨result, cost, wrap result hr, hw, Nat.le_trans hcost hm.le,
        Or.inl (Nat.lt_of_le_of_lt hcost hm)⟩
    cases t with
    | var v => exact ⟨.var v args, fuel, .var v args, h, Nat.le_refl _, Or.inr (Or.inr ⟨v, rfl⟩)⟩
    | app f x =>
      cases h with
      | app h => exact advance (Nat.lt_succ_self _) f (x :: args) h (fun _ hr => .app hr)
    | const t =>
      cases t with
      | app f x =>
        cases h with
        | codeApp h =>
          exact advance (Nat.lt_succ_self _) (.const f) (.const x :: args) h (fun _ hr => .constApp hr)
      | top =>
        cases h with
        | top => exact ⟨.top, 1, .top args, .top [], Nat.le_refl _, Or.inr (Or.inl rfl)⟩
      | bot => cases h
      | s =>
        rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨g, ⟨⟩ | ⟨x, args⟩⟩⟩ <;> cases h
        rename_i h
        exact advance (Nat.lt_succ_self _) (.app (.app f x) (.app g x)) args h (fun _ hr => .s hr)
      | k =>
        rcases args with ⟨⟩ | ⟨x, ⟨⟩ | ⟨y, args⟩⟩ <;> cases h
        rename_i h
        exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .k hr)
      | ident =>
        rcases args with ⟨⟩ | ⟨x, args⟩ <;> cases h
        rename_i h
        exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .i hr)
      | compose =>
        rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨g, ⟨⟩ | ⟨x, args⟩⟩⟩ <;> cases h
        rename_i h
        exact advance (Nat.lt_succ_self _) (.app f (.app g x)) args h (fun _ hr => .b hr)
      | copy =>
        rcases args with ⟨⟩ | ⟨f, ⟨⟩ | ⟨x, args⟩⟩ <;> cases h
        rename_i h
        exact advance (Nat.lt_succ_self _) (.app (.app f x) x) args h (fun _ hr => .w hr)
      | j =>
        rcases args with ⟨⟩ | ⟨x, ⟨⟩ | ⟨y, args⟩⟩ <;> cases h
        · rename_i h
          exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .jLeft hr)
        · rename_i h
          exact advance (Nat.lt_succ_self _) y args h (fun _ hr => .jRight hr)

end HeadExposure

end Hstar.Observation
