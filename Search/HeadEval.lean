module

public import Hstar.Observation

/-!
# Certified bounded head search

Success carries a proof of the observation it reports. Failure means only
that this fuel bound found no success. Search modules are separate from the
proof-library entry point.
-/

@[expose] public section

namespace Hstar.Search

open Observation

/-- A proof-carrying evaluator; proof payloads are erased by compilation. -/
def observe : Nat → (t : Code) → (args : List Code) → Option (PLift (Succeeds t args))
  | 0, _, _ => none
  | _fuel + 1, .top, args => some ⟨.top args⟩
  | fuel + 1, .app f x, args => (observe fuel f (x :: args)).map (fun h => ⟨.app h.down⟩)
  | fuel + 1, .s, f :: g :: x :: args =>
      (observe fuel (.app (.app f x) (.app g x)) args).map (fun h => ⟨.s h.down⟩)
  | fuel + 1, .k, x :: _y :: args => (observe fuel x args).map (fun h => ⟨.k h.down⟩)
  | fuel + 1, .ident, x :: args => (observe fuel x args).map (fun h => ⟨.i h.down⟩)
  | fuel + 1, .compose, f :: g :: x :: args =>
      (observe fuel (.app f (.app g x)) args).map (fun h => ⟨.b h.down⟩)
  | fuel + 1, .copy, f :: x :: args =>
      (observe fuel (.app (.app f x) x) args).map (fun h => ⟨.w h.down⟩)
  | fuel + 1, .j, x :: y :: args =>
      match observe fuel x args with
      | some h => some ⟨.j_left h.down⟩
      | none => (observe fuel y args).map (fun h => ⟨.j_right h.down⟩)
  | _fuel + 1, _, _ => none

def headSucceeds (fuel : Nat) (t : Code) (args : List Code) : Bool :=
  (observe fuel t args).isSome

theorem headSucceeds_sound {fuel : Nat} {t : Code} {args : List Code}
    (h : headSucceeds fuel t args = true) : Succeeds t args := by
  cases heval : observe fuel t args with
  | none => simp only [headSucceeds, heval, Option.isSome_none, Bool.false_eq_true] at h
  | some hp => exact hp.down

end Hstar.Search
