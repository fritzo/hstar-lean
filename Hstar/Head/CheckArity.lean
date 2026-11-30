module

public import Hstar.Head.Check
public import Mathlib.Logic.Function.Iterate

/-!
# Head arity checks at arbitrary depth

The same finite checker detects any positive number of extra constant
binders or extra applications to BOT. These are the general arity-error
lemmas needed by the Böhm-tree separation argument.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- A finite composition power, with power zero equal to I. -/
def power (f : Behavior) : Nat → Behavior
  | 0 => Algebra.denote .identity
  | n + 1 => Algebra.comp f (power f n)

theorem power_apply (f : Behavior) (n : Nat) (x : Behavior) :
    app (power f n) x = (app f)^[n] x := by
  induction n with
  | zero => exact identity_apply x
  | succ n ih =>
    rw [power, comp_apply, ih, Function.iterate_succ_apply']

theorem push_raise (x : Behavior) : app push (app raise x) = x := by
  rw [push_apply]
  exact k_apply x ⊥

theorem raiseAction_iterate_at (n : Nat) (f x : Behavior) :
    app ((app raiseAction)^[n] f) x =
      (app lower)^[n] (app f ((app raise)^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (app raiseAction), raiseAction_apply,
      comp_apply, comp_apply, ih, Function.iterate_succ_apply' (app lower),
      Function.iterate_succ_apply (app raise)]

theorem raise_iterate_le_headCheck {f g : Behavior} (h : g ≤ app headCheck f)
    (n : Nat) : (app raiseAction)^[n] g ≤ app headCheck f := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact raise_le_headCheck ih

theorem lower_iterate_top (n : Nat) : (app lower)^[n] ⊤ = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, lower_apply, top_apply]

/-- Pull/push followed by n+1 raise/lower checks detects n+1 extra binders. -/
theorem raise_iterate_pull_power (n : Nat) :
    (app raiseAction)^[n + 1] (app pullAction (power raise (n + 1))) = ⊤ := by
  apply ext
  intro x
  rw [raiseAction_iterate_at, pullAction_apply, comp_apply, comp_apply, power_apply,
    Function.iterate_succ_apply' (app raise), push_raise,
    Function.iterate_succ_apply' (app lower),
    Function.LeftInverse.iterate lower_raise n, lower_pull, top_apply]

theorem raise_iterate_push_power (n : Nat) :
    (app raiseAction)^[n] (power push n) = power lower n := by
  apply ext
  intro x
  rw [raiseAction_iterate_at, power_apply,
    Function.LeftInverse.iterate push_raise n, power_apply]

theorem pull_lower_power (n : Nat) : app pullAction (power lower (n + 1)) = ⊤ := by
  apply ext
  intro x
  rw [pullAction_apply, comp_apply, comp_apply, power_apply,
    Function.iterate_succ_apply (app lower), lower_pull, lower_iterate_top,
    push_apply, top_apply, top_apply]

/-- Every positive number of constant binders is raised to TOP. -/
theorem headCheck_raise_power (n : Nat) : app headCheck (power raise (n + 1)) = ⊤ := by
  have h := raise_iterate_le_headCheck (pull_le_headCheck (le_headCheck (power raise (n + 1))))
    (n + 1)
  rw [raise_iterate_pull_power] at h
  exact h.antisymm' _root_.le_top

/-- Every positive number of extra applications to BOT is raised to TOP. -/
theorem headCheck_push_power (n : Nat) : app headCheck (power push (n + 1)) = ⊤ := by
  have h := raise_iterate_le_headCheck (le_headCheck (power push (n + 1))) (n + 1)
  rw [raise_iterate_push_power] at h
  have ht := pull_le_headCheck h
  rw [pull_lower_power] at ht
  exact ht.antisymm' _root_.le_top

/-- A TOP probe under n+1 constant binders, after n BOT probes. -/
def bubble (n : Nat) : Behavior :=
  Algebra.comp (power raise (n + 1)) (Algebra.comp lower (power push n))

theorem raise_iterate_bubble (n : Nat) :
    (app raiseAction)^[n] (bubble n) = Algebra.comp raise lower := by
  apply ext
  intro x
  rw [raiseAction_iterate_at, bubble, comp_apply, comp_apply, power_apply,
    power_apply, Function.LeftInverse.iterate push_raise n,
    Function.iterate_succ_apply (app raise),
    Function.LeftInverse.iterate lower_raise n, comp_apply]

theorem pull_raise_lower : app pullAction (Algebra.comp raise lower) = ⊤ := by
  apply ext
  intro x
  rw [pullAction_apply, comp_apply, comp_apply, comp_apply, push_raise,
    lower_pull, top_apply]

/-- Errors can be bubbled outward through any finite matching arity. -/
theorem headCheck_bubble (n : Nat) : app headCheck (bubble n) = ⊤ := by
  have h := raise_iterate_le_headCheck (le_headCheck (bubble n)) n
  rw [raise_iterate_bubble] at h
  have ht := pull_le_headCheck h
  rw [pull_raise_lower] at ht
  exact ht.antisymm' _root_.le_top

end Hstar.Observation.Behavior
