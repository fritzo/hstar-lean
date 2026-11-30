module

import Hstar.StrictPairCompleteness
import Hstar.Pair.JoinObstruction
public import Hstar.Polynomial.Closure
public import Hstar.Polynomial.Types
import Hstar.Polynomial.Composition

/-!
# Different handler counts need not compose to DIV

The one-slot, zero-payload cast fixes identity I. For the two-slot,
one-payload signature, erasure of I gives I (K z) (K z) = z, where
K x y = x. Hence the second cast's output is natural and is not top.
Their composition differs from DIV, which sends the nonbottom I to top.
-/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

/-- Valid sources cannot be raised to TOP: naturality at the bottom
section separates every natural output from TOP. -/
theorem Cast.not_top_of_valid {m : Nat} {a : Fin m → Nat} (c : Cast a)
    {f : Behavior} (hf : Valid a f) : app c.raw f ≠ ⊤ := by
  intro ht
  have h := raw_natural c f hf ⊥ (fun _ => ⊥)
  rw [ht, applyList_top, bot_apply] at h
  exact _root_.top_ne_bot (h.antisymm _root_.bot_le)

theorem identity_valid_two_unary :
    Valid (fun _ : Fin 2 => 1) (Algebra.denote .identity) := by
  intro z
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append]
  change app (app (Algebra.denote .identity) (app (Algebra.denote .k) z))
    (app (Algebra.denote .k) z) ≤ z
  rw [Observation.Behavior.identity_apply, Observation.Behavior.k_apply]

theorem identity_fixed_one_nullary :
    app (raw (fun _ : Fin 1 => 0)) (Algebra.denote .identity) = Algebra.denote .identity := by
  apply (cast _).fixed_constructor (Algebra.denote .identity) 0 [] rfl
  intro env
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, applyList]
  exact Observation.Behavior.identity_apply _

/-- Concrete refutation of the different-handler-count clause of C4.5. -/
theorem different_handler_counts_not_div :
    Algebra.comp (raw (fun _ : Fin 2 => 1)) (raw (fun _ : Fin 1 => 0)) ≠ div := by
  intro h
  have he := congrArg (fun f => app f (Algebra.denote .identity)) h
  rw [Observation.Behavior.comp_apply, identity_fixed_one_nullary,
    div_eq_top_of_ne_bot identity_ne_bot] at he
  exact (cast (fun _ : Fin 2 => 1)).not_top_of_valid identity_valid_two_unary he

end Hstar.Polynomial
