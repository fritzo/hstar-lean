module

public import Hstar.BoundedHead
import Mathlib.Data.Nat.Basic

/-! Symbolic capture when the full argument stack is available. -/

@[expose] public section

namespace Hstar.Observation.headExplore

/-- No protected unknown tail means no minimum symbolic prefix is needed. -/
theorem captures_full {α : Type} (env : α → Code) (fuel : Nat) :
    ∀ (t : HeadExpr α) (args : List (HeadExpr α)),
      Within fuel (t.instantiate env) (args.map (HeadExpr.instantiate env)) →
        Captures env fuel t args [] := by
  induction fuel with
  | zero => intro t args hw; cases hw
  | succ n ih =>
    intro t args hw
    have advance (u : HeadExpr α) (xs : List (HeadExpr α))
        (hh : Within n (u.instantiate env) (xs.map (HeadExpr.instantiate env)))
        (hin : ∀ r, r ∈ headExplore n u xs → r ∈ headExplore (n + 1) t args) :
        Captures env (n + 1) t args [] := by
      obtain ⟨r, cost, hr, hc, hcost, _⟩ := ih u xs hh
      exact ⟨r, cost, hin r hr, hc, hcost.trans (Nat.le_succ n),
        Or.inl (hcost.trans_lt (Nat.lt_succ_self n))⟩
    cases t with
    | var v =>
      refine ⟨.var v args, n + 1, List.mem_singleton_self _, ?_, le_rfl,
        Or.inr (Or.inr ⟨v, rfl⟩)⟩
      simpa only [HeadResult.head, HeadResult.stack, HeadExpr.instantiate, List.append_nil] using hw
    | app f x =>
      cases hw with | app hw => exact advance f (x :: args) hw (fun _ h => h)
    | const t =>
      cases t with
      | app f x =>
        cases hw with | app hw => exact advance (.const f) (.const x :: args) hw (fun _ h => h)
      | top =>
        cases hw with
        | top => exact ⟨.top, 1, List.mem_singleton_self _, .top [], le_rfl, Or.inr (Or.inl rfl)⟩
      | bot => cases hw
      | s =>
        cases args with
        | nil => cases hw
        | cons f args => cases args with
          | nil => cases hw
          | cons g args => cases args with
            | nil => cases hw
            | cons x args =>
              cases hw with
              | s hw => exact advance (.app (.app f x) (.app g x)) args hw (fun _ h => h)
      | k =>
        cases args with
        | nil => cases hw
        | cons x args => cases args with
          | nil => cases hw
          | cons _y args =>
            cases hw with | k hw => exact advance x args hw (fun _ h => h)
      | ident =>
        cases args with
        | nil => cases hw
        | cons x args =>
          cases hw with | i hw => exact advance x args hw (fun _ h => h)
      | compose =>
        cases args with
        | nil => cases hw
        | cons f args => cases args with
          | nil => cases hw
          | cons g args => cases args with
            | nil => cases hw
            | cons x args =>
              cases hw with
              | b hw => exact advance (.app f (.app g x)) args hw (fun _ h => h)
      | copy =>
        cases args with
        | nil => cases hw
        | cons f args => cases args with
          | nil => cases hw
          | cons x args =>
            cases hw with | w hw => exact advance (.app (.app f x) x) args hw (fun _ h => h)
      | j =>
        cases args with
        | nil => cases hw
        | cons x args => cases args with
          | nil => cases hw
          | cons y args =>
            cases hw with
            | j_left hw => exact advance x args hw (fun _ h => List.mem_append_left _ h)
            | j_right hw => exact advance y args hw (fun _ h => List.mem_append_right _ h)

end Hstar.Observation.headExplore
