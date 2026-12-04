module

public import Hstar.Hereditary.CodeNegative
import Hstar.Hereditary.CodeUniversal

/-!
# Applying fixed points at negative payloads

At a code whose bound atoms occur only positively, the code cast is its
single instance at `(DIV, BOT)` (`codeRaw_eq_div_instance`), whatever the
polarity of `any`. That makes the fixed points explicit: they are the
outputs of that instance (`codeRaw_fixed_iff_div`).

It also gives the application rule at such codes with no condition on the
argument (`codeRaw_app_fixed_of_boundAt`): if `f` is fixed at `a -> b` and
the bound atoms of `a -> b` occur only positively, then `f x` is fixed at
`b` for every `x`. The instance writes `f x` as the cast at `b` of
`f (s_a x)`, and the cast at `b` is idempotent. Here `a` may contain `any`
at either polarity, for example at `(a -> any) -> a`
(`negAnyCode_app_fixed`), where the rule for covers does not apply
(`negAnyCode_fixed_not_typedCover`).

A second criterion asks only about the argument
(`codeRaw_app_fixed_of_section_le`): if `x <= s_a x` for the section `s_a`
of every admissible assignment, then `f x` is fixed at `b` for every `f`
fixed at `a -> b`, whatever the polarities in `b`. The fixed points at
`a -> any` are constant functions, so every section leaves them unchanged
(`varAny_fixed_section_le`). Hence the rule holds at
`(a -> any) -> a -> a` (`mixCode_app_fixed`), where the bound atom occurs
at both polarities.

The rule remains open at domains whose fixed points can be moved down by
a section, such as `(a -> any) -> a`, inside codes whose bound atoms occur
at both polarities.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- At a code whose bound atoms occur only positively, the fixed points are
the outputs of the instance at `(DIV, BOT)`. -/
theorem codeRaw_fixed_iff_div {n : Nat} (t : Code n) (ht : Code.BoundAt true t) (x : Behavior) :
    app (codeRaw t) x = x ↔
      ∃ y, app (probePair (extendAssign (divAssign n)) t).1 y = x := by
  rw [← codeRaw_eq_div_instance t ht]
  constructor
  · intro h
    exact ⟨x, h⟩
  · rintro ⟨y, rfl⟩
    exact (codeRaw_isClosure_all t).idempotent y

/-- Application rule at codes whose bound atoms occur only positively: a
fixed point at `a -> b` sends every argument to a fixed point at `b`. -/
theorem codeRaw_app_fixed_of_boundAt {n : Nat} {a b : Code n}
    (h : Code.BoundAt true (.arrow a b)) {f : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (x : Behavior) :
    app (codeRaw b) (app f x) = app f x := by
  have hx : app f x = app (codeRaw b)
      (app f (app (probePair (extendAssign (divAssign n)) a).2 x)) := by
    conv_lhs => rw [← hf, codeRaw_eq_div_instance _ h, probe_retract_at]
    rw [codeRaw_eq_div_instance b h.2]
  rw [hx, (codeRaw_isClosure_all b).idempotent]

/-- At `(a -> any) -> a`, every fixed point applied to anything is fixed at
the bound atom, that is, lies in `{BOT, TOP}`. -/
theorem negAnyCode_app_fixed {f : Behavior} (hf : app (codeRaw negAnyCode) f = f)
    (x : Behavior) : app (codeRaw (Code.var (0 : Fin 1))) (app f x) = app f x :=
  codeRaw_app_fixed_of_boundAt negAnyCode_boundAt hf x

/-- Application rule for arguments that every section moves up. -/
theorem codeRaw_app_fixed_of_section_le {n : Nat} {a b : Code n} {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f)
    (hx : ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
      x ≤ app (probePair (extendAssign ρ) a).2 x) :
    app (codeRaw b) (app f x) = app f x := by
  apply le_antisymm ?_ (codeRaw_extensive b _)
  apply (codeRaw_head_le_iff b (app f x) _ []).mpr
  intro ρ hρ
  have h := transport_le_codeRaw (.arrow a b) hρ f
  have h1 := app_mono h (le_refl x)
  rw [hf, probe_retract_at] at h1
  exact (app_mono le_rfl (app_mono le_rfl (hx ρ hρ))).trans h1

local notation "TOP" => (Top.top : Behavior)

private theorem admissible_bot_top : Algebra.Admissible (⊥ : Behavior) TOP := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app ⊥ (app TOP x) ≤ x
  rw [bot_apply]
  exact _root_.bot_le

/-- Fixed points at `a -> any` are moved up by every section. -/
theorem varAny_fixed_section_le {n : Nat} (i : Fin n) {x : Behavior}
    (hx : app (codeRaw (.arrow (Code.var i) Code.any)) x = x)
    (ρ : Fin n → PairData) :
    x ≤ app (probePair (extendAssign ρ) (.arrow (Code.var i) Code.any)).2 x := by
  have hconst (y z : Behavior) : app x y ≤ app x z := by
    have h := transport_le_codeRaw (.arrow (Code.var i) Code.any)
      (ρ := fun _ => (⊥, TOP)) (fun _ => admissible_bot_top) x
    have h1 := app_mono h (le_refl z)
    rw [hx, probe_retract_at] at h1
    change app (Algebra.denote .identity) (app x (app TOP z)) ≤ app x z at h1
    rw [Behavior.identity_apply, top_apply] at h1
    exact (app_mono le_rfl _root_.le_top).trans h1
  apply le_of_app_le
  intro y
  rw [probe_section_at]
  change app x y ≤ app (Algebra.denote .identity) (app x (app (ρ i).1 y))
  rw [Behavior.identity_apply]
  exact hconst _ _

/-- Application rule at `(a -> any) -> a -> a`: a fixed point applied to a
fixed point at `a -> any` gives a fixed point at `a -> a`. -/
theorem mixCode_app_fixed {f x : Behavior} (hf : app (codeRaw mixCode) f = f)
    (hx : app (codeRaw (.arrow (Code.var (0 : Fin 1)) Code.any)) x = x) :
    app (codeRaw (.arrow (Code.var (0 : Fin 1)) (Code.var 0))) (app f x) = app f x :=
  codeRaw_app_fixed_of_section_le hf fun ρ _ => varAny_fixed_section_le 0 hx ρ

end Hstar.Hereditary
