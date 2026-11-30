module

public import Hstar.Head.Exposure
import Mathlib.Data.Nat.Basic

/-!
# Observation-preserving symbolic head replay

Replay a particular successful computation under arbitrary closed arguments,
retaining the successful residual computation. A genuine head step strictly
decreases its fuel; the exceptions are an already exposed variable or TOP.
This preserves the demand on head arguments for recursive Böhm approximation.
-/

@[expose] public section

namespace Hstar.Observation

def HeadExpr.instantiate {α : Type} (env : α → Code) : HeadExpr α → Code
  | .var v => env v
  | .const t => t
  | .app f x => .app (f.instantiate env) (x.instantiate env)

def HeadResult.head {α : Type} (env : α → Code) : HeadResult α → Code
  | .top => .top
  | .var v _ => env v

def HeadResult.stack {α : Type} (env : α → Code) : HeadResult α → List Code
  | .top => []
  | .var _ args => args.map (HeadExpr.instantiate env)

namespace HeadExposure

def Replays {α : Type} (env : α → Code) (t : HeadExpr α) (args : List (HeadExpr α))
    (fuel : Nat) : Prop :=
  ∃ (result : HeadResult α) (cost : Nat), HeadExposure t args result ∧
    Within cost (result.head env) (result.stack env) ∧ cost ≤ fuel ∧
      (cost < fuel ∨ result = .top ∨ ∃ v, t = .var v)

theorem replay {α : Type} (env : α → Code) (fuel : Nat) :
    ∀ (t : HeadExpr α) (args : List (HeadExpr α)),
      Within fuel (t.instantiate env) (args.map (HeadExpr.instantiate env)) →
        Replays env t args fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t args h
    have advance {m : Nat} (hm : m < fuel) (u : HeadExpr α) (xs : List (HeadExpr α))
        (hh : Within m (u.instantiate env) (xs.map (HeadExpr.instantiate env)))
        (wrap : ∀ result, HeadExposure u xs result → HeadExposure t args result) :
        Replays env t args fuel := by
      obtain ⟨result, cost, hr, hw, hcost, _⟩ := ih m hm u xs hh
      exact ⟨result, cost, wrap result hr, hw, hcost.trans hm.le,
        Or.inl (hcost.trans_lt hm)⟩
    cases t with
    | var v => exact ⟨.var v args, fuel, .var v args, h, le_rfl, Or.inr (Or.inr ⟨v, rfl⟩)⟩
    | app f x =>
      cases h with
      | app h => exact advance (Nat.lt_succ_self _) f (x :: args) h (fun _ hr => .app hr)
    | const t =>
      cases t with
      | app f x =>
        cases h with
        | app h =>
          exact advance (Nat.lt_succ_self _) (.const f) (.const x :: args) h
            (fun _ hr => .constApp hr)
      | top =>
        cases h with
        | top => exact ⟨.top, 1, .top args, .top [], le_rfl, Or.inr (Or.inl rfl)⟩
      | bot => cases h
      | s =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args =>
              cases h with
              | s h =>
                exact advance (Nat.lt_succ_self _) (.app (.app f x) (.app g x)) args h
                  (fun _ hr => .s hr)
      | k =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args =>
            cases h with
            | k h => exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .k hr)
      | ident =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases h with
          | i h => exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .i hr)
      | compose =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons g args =>
            cases args with
            | nil => cases h
            | cons x args =>
              cases h with
              | b h => exact advance (Nat.lt_succ_self _) (.app f (.app g x)) args h (fun _ hr => .b hr)
      | copy =>
        cases args with
        | nil => cases h
        | cons f args =>
          cases args with
          | nil => cases h
          | cons x args =>
            cases h with
            | w h => exact advance (Nat.lt_succ_self _) (.app (.app f x) x) args h (fun _ hr => .w hr)
      | j =>
        cases args with
        | nil => cases h
        | cons x args =>
          cases args with
          | nil => cases h
          | cons y args =>
            cases h with
            | j_left h => exact advance (Nat.lt_succ_self _) x args h (fun _ hr => .jLeft hr)
            | j_right h => exact advance (Nat.lt_succ_self _) y args h (fun _ hr => .jRight hr)

end HeadExposure
end Hstar.Observation
