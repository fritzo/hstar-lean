module

public import Hstar.Head.Replay
import Mathlib.Data.Nat.Basic

/-!
# Finite symbolic head exploration

Explore both branches of every reachable join. A sufficiently long symbolic
prefix isolates the unexplored tail of an actual argument stack: a trace
with fuel n cannot run past 3*n symbolic arguments before exposing its head.
-/

@[expose] public section

namespace Hstar.Observation

def headExplore {α : Type} : Nat → HeadExpr α → List (HeadExpr α) → List (HeadResult α)
  | 0, _, _ => []
  | _n + 1, .var v, args => [.var v args]
  | n + 1, .app f x, args => headExplore n f (x :: args)
  | _n + 1, .const .top, _args => [.top]
  | n + 1, .const (.app f x), args => headExplore n (.const f) (.const x :: args)
  | n + 1, .const .s, f :: g :: x :: args =>
      headExplore n (.app (.app f x) (.app g x)) args
  | n + 1, .const .k, x :: _y :: args => headExplore n x args
  | n + 1, .const .ident, x :: args => headExplore n x args
  | n + 1, .const .compose, f :: g :: x :: args => headExplore n (.app f (.app g x)) args
  | n + 1, .const .copy, f :: x :: args => headExplore n (.app (.app f x) x) args
  | n + 1, .const .j, x :: y :: args => headExplore n x args ++ headExplore n y args
  | _n + 1, .const _, _args => []

namespace headExplore

theorem sound {α : Type} (n : Nat) (t : HeadExpr α) (args : List (HeadExpr α))
    (result : HeadResult α) (h : result ∈ headExplore n t args) : HeadExposure t args result := by
  induction n generalizing t args with
  | zero => cases h
  | succ n ih =>
    cases t with
    | var v =>
      have he : result = .var v args := List.mem_singleton.mp h
      subst result
      exact .var v args
    | app f x => exact .app (ih f (x :: args) h)
    | const t =>
      cases t with
      | app f x => exact .constApp (ih (.const f) (.const x :: args) h)
      | top =>
        have he : result = .top := List.mem_singleton.mp h
        subst result
        exact .top args
      | bot => cases h
      | s =>
        cases args with
        | nil => cases h
        | cons f args => cases args with
          | nil => cases h
          | cons g args => cases args with
            | nil => cases h
            | cons x args => exact .s (ih _ args h)
      | k =>
        cases args with
        | nil => cases h
        | cons x args => cases args with
          | nil => cases h
          | cons _y args => exact .k (ih x args h)
      | ident =>
        cases args with
        | nil => cases h
        | cons x args => exact .i (ih x args h)
      | compose =>
        cases args with
        | nil => cases h
        | cons f args => cases args with
          | nil => cases h
          | cons g args => cases args with
            | nil => cases h
            | cons x args => exact .b (ih _ args h)
      | copy =>
        cases args with
        | nil => cases h
        | cons f args => cases args with
          | nil => cases h
          | cons x args => exact .w (ih _ args h)
      | j =>
        cases args with
        | nil => cases h
        | cons x args => cases args with
          | nil => cases h
          | cons y args =>
            rcases List.mem_append.mp h with h | h
            · exact .jLeft (ih x args h)
            · exact .jRight (ih y args h)

def Captures {α : Type} (env : α → Code) (fuel : Nat) (t : HeadExpr α)
    (args : List (HeadExpr α)) (tail : List Code) : Prop :=
  ∃ (result : HeadResult α) (cost : Nat), result ∈ headExplore fuel t args ∧
    Within cost (result.head env) (result.stack env ++ tail) ∧ cost ≤ fuel ∧
      (cost < fuel ∨ result = .top ∨ ∃ v, t = .var v)

/-- Capture a successful trace without inspecting its unknown stack tail. -/
theorem captures {α : Type} (env : α → Code) (fuel : Nat) :
    ∀ (t : HeadExpr α) (args : List (HeadExpr α)) (tail : List Code),
      3 * fuel ≤ args.length →
      Within fuel (t.instantiate env) (args.map (HeadExpr.instantiate env) ++ tail) →
        Captures env fuel t args tail := by
  induction fuel with
  | zero => intro t args tail _ hw; cases hw
  | succ n ih =>
    intro t args tail hlen hw
    have advance (u : HeadExpr α) (xs : List (HeadExpr α))
        (hh : Within n (u.instantiate env) (xs.map (HeadExpr.instantiate env) ++ tail))
        (hl : 3 * n ≤ xs.length)
        (hin : ∀ r, r ∈ headExplore n u xs → r ∈ headExplore (n + 1) t args) :
        Captures env (n + 1) t args tail := by
      obtain ⟨r, cost, hr, hc, hcost, _⟩ := ih u xs tail hl hh
      exact ⟨r, cost, hin r hr, hc, hcost.trans (Nat.le_succ n),
        Or.inl (hcost.trans_lt (Nat.lt_succ_self n))⟩
    cases t with
    | var v =>
      exact ⟨.var v args, n + 1, List.mem_singleton_self _, hw, le_rfl,
        Or.inr (Or.inr ⟨v, rfl⟩)⟩
    | app f x =>
      cases hw with
      | app hw =>
        apply advance f (x :: args) hw ?_ (fun _ h => h)
        simp only [List.length_cons]
        omega
    | const t =>
      cases t with
      | app f x =>
        cases hw with
        | app hw =>
          apply advance (.const f) (.const x :: args) hw ?_ (fun _ h => h)
          simp only [List.length_cons]
          omega
      | top =>
        cases hw with
        | top => exact ⟨.top, 1, List.mem_singleton_self _, .top tail, le_rfl,
            Or.inr (Or.inl rfl)⟩
      | bot => cases hw
      | s =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons f args => cases args with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons g args => cases args with
            | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
            | cons x args =>
              cases hw with
              | s hw =>
                apply advance (.app (.app f x) (.app g x)) args hw ?_ (fun _ h => h)
                simp only [List.length_cons] at hlen
                omega
      | k =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons x args => cases args with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons _y args =>
            cases hw with
            | k hw =>
              apply advance x args hw ?_ (fun _ h => h)
              simp only [List.length_cons] at hlen
              omega
      | ident =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons x args =>
          cases hw with
          | i hw =>
            apply advance x args hw ?_ (fun _ h => h)
            simp only [List.length_cons] at hlen
            omega
      | compose =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons f args => cases args with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons g args => cases args with
            | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
            | cons x args =>
              cases hw with
              | b hw =>
                apply advance (.app f (.app g x)) args hw ?_ (fun _ h => h)
                simp only [List.length_cons] at hlen
                omega
      | copy =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons f args => cases args with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons x args =>
            cases hw with
            | w hw =>
              apply advance (.app (.app f x) x) args hw ?_ (fun _ h => h)
              simp only [List.length_cons] at hlen
              omega
      | j =>
        cases args with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons x args => cases args with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons y args =>
            cases hw with
            | j_left hw =>
              apply advance x args hw ?_ (fun _ h => List.mem_append_left _ h)
              simp only [List.length_cons] at hlen
              omega
            | j_right hw =>
              apply advance y args hw ?_ (fun _ h => List.mem_append_right _ h)
              simp only [List.length_cons] at hlen
              omega

end headExplore
end Hstar.Observation
