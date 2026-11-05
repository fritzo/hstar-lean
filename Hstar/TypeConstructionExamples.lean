module

public import Hstar.ClosureTypeCodes
public import Hstar.BasicTypes
public import Hstar.AlgebraicTypes
public import Hstar.Boox

/-!
# Exact old-type bridges and new type-code examples

All six original raw A closures are instances of the uniform polynomial
family. A signature [n₀,...] lists constructor payload arities, in reverse
handler-application order. The examples also check a recursive arrow code,
the identity recursive code, and a nonclosure produced by an arbitrary A
callback. Thus the grammar theorem has real hypotheses on generators.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.TypeConstruction.Examples

open Observation (Behavior)
open Observation.Behavior

def divCast : Polynomial.Cast (m := 0) Fin.elim0 where
  raw := div
  transport := fun r _ => r
  transport_apply := by intro r s f env; rfl
  head_le_iff := by
    intro f xs z
    have h := aConstructor_head_le_iff (Algebra.denote .k) (f :: xs) z
    simpa only [applyList, aConstructor_k, k_apply] using h

def semiCast : Polynomial.Cast (fun _ : Fin 1 => 0) where
  raw := rawSemi
  transport := fun r s => app (app (Algebra.denote .semiTransport) r) s
  transport_apply := by
    intro r s f env
    change app (app (app (app (Algebra.denote .semiTransport) r) s) f) (env 0) =
      app r (app f (app s (env 0)))
    rw [semiTransport_apply, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .semiTransport) (f :: xs) z

def booolCast : Polynomial.Cast (fun _ : Fin 2 => 0) where
  raw := rawBoool
  transport := booolTransport
  transport_apply := by
    intro r s f env
    change app (app (app (booolTransport r s) f) (env 1)) (env 0) =
      app r (app (app f (app s (env 1))) (app s (env 0)))
    exact booolTransport_apply _ _ _ _ _
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .booolTransport) (f :: xs) z

theorem polynomial_div : Polynomial.raw (m := 0) Fin.elim0 = div := divCast.raw_eq.symm
theorem polynomial_semi : Polynomial.raw (fun _ : Fin 1 => 0) = rawSemi := semiCast.raw_eq.symm
theorem polynomial_boool : Polynomial.raw (fun _ : Fin 2 => 0) = rawBoool := booolCast.raw_eq.symm
theorem polynomial_boox : Polynomial.raw (fun _ : Fin 1 => 1) = rawBoox := rfl
theorem polynomial_maaybe : Polynomial.raw maaybeArity = rawMaaybe := maaybeCast.raw_eq.symm
theorem polynomial_suum : Polynomial.raw suumArity = rawSuum := suumCast.raw_eq.symm
theorem polynomial_prood : Polynomial.raw proodArity = rawProod := proodCast.raw_eq.symm

/-- A three-constructor signature with nullary, binary, and ternary cases. -/
def mixed : Code 0 := .polynomial [0, 2, 3]

/-- Recursion may occur in an arrow domain; recursion is within closures. -/
def recursiveArrow : Code 0 := .mu (.arr (.var 0) (.polynomial [2]))

def identityAtoms : Nat → Term := fun _ => .identity

theorem mixed_isClosure : IsClosure (Algebra.denote (mixed.closedTerm identityAtoms)) :=
  mixed.closedTerm_isClosure identityAtoms (fun _ => isClosure_identity)

theorem recursiveArrow_isClosure :
    IsClosure (Algebra.denote (recursiveArrow.closedTerm identityAtoms)) :=
  recursiveArrow.closedTerm_isClosure identityAtoms (fun _ => isClosure_identity)

theorem recursiveArrow_unfold : recursiveArrow.denote identityAtoms Fin.elim0 =
    arrow (recursiveArrow.denote identityAtoms Fin.elim0) (Polynomial.raw (fun _ : Fin 1 => 2)) := by
  have h := Code.denote_mu_unfold identityAtoms (fun _ => isClosure_identity)
    Fin.elim0 (fun i => Fin.elim0 i) (.arr (.var 0) (.polynomial [2]))
  exact h

theorem identity_recursion :
    (Code.mu (.var 0) : Code 0).denote identityAtoms Fin.elim0 = Algebra.denote .identity := by
  rw [Code.denote_mu]
  have hi : Algebra.eval Fin.elim0 ((Code.var 0 : Code 1).compile identityAtoms).bindFin =
      (Algebra.denote .identity : Behavior) := by
    apply ext
    intro x
    rw [Code.body_function_apply]
    exact (Observation.Behavior.identity_apply x).symm
  rw [hi, closedFixedPoint_identity]

theorem not_isClosure_k : ¬ IsClosure (Algebra.denote .k) := by
  intro h
  have hh := h.extensive (Algebra.denote .identity)
  have hp := app_mono (app_mono hh (le_refl (⊤ : Behavior))) (le_refl (⊥ : Behavior))
  rw [k_apply, Observation.Behavior.identity_apply, top_apply,
    Observation.Behavior.identity_apply] at hp
  exact Observation.Behavior.bot_ne_top (_root_.bot_le.antisymm hp)

/-- Even a finite constant callback can make A return a nonclosure. -/
def badGenerator : Term := .app .k (.app .k .k)

theorem a_badGenerator :
    app aConstructor (Algebra.denote badGenerator) = Algebra.denote .k := by
  have hc (r s : Behavior) : app (app (Algebra.denote badGenerator) r) s = Algebra.denote .k := by
    change app (app (app (Algebra.denote .k) (app (Algebra.denote .k) (Algebra.denote .k))) r) s = _
    rw [k_apply, k_apply]
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    exact (hc r s).le
  · have h := (aConstructor_head_le_iff _ []
      (app aConstructor (Algebra.denote badGenerator))).mp le_rfl _ _ Algebra.admissible_identity
    exact (hc _ _).ge.trans h

theorem a_badGenerator_not_closure : ¬ IsClosure (app aConstructor (Algebra.denote badGenerator)) := by
  rw [a_badGenerator]
  exact not_isClosure_k

end Hstar.TypeConstruction.Examples
