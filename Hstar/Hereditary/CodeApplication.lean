module

public import Hstar.Hereditary.CodeClosure
import Hstar.Hereditary.CodeReadback

/-!
# Applying fixed points of code casts

Covers by finite code-typed terms are closed under application: if `f` is
covered at `a -> b` and `x` is covered at `a`, then `f x` is covered at
`b` (`CodeTypedCover.app`). The proof approximates `f` in the context that
applies it to `x`, and then `x` in the context that applies the typed
witness for `f`. Covers are fixed by the code cast for every code
(`codeRaw_fixes_of_typedCover`), so `f x` is fixed at `b`.

When fixed points are exactly the covers, this gives an application rule
for fixed points (`codeRaw_fixed_app`):

```text
A ga f = f    A gb x = x
------------------------
   A gc (f x) = f x
```

for codes `a`, `b` with `a -> b` positive and `a` positive, where `ga`,
`gb`, `gc` are the generators of `a -> b`, `a` and `b`. This means `a`
has no `any` and `b` is positive. At a domain with `any` the fixed
points need not be covers (`negAnyCode_fixed_not_typedCover`).
`Hstar.Hereditary.CodeGenericApplication` proves the rule at every code
with finitely many bound variables (`codeRaw_fixed_app_all`).
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

private theorem exists_code_rep (x : Behavior) : ∃ t : Observation.Code, ofCode t = x := by
  induction x using Quotient.inductionOn with | h t
  exact ⟨t, rfl⟩

/-- Covers by code-typed terms are closed under application. -/
theorem CodeTypedCover.app {n : Nat} {a b : Code n} {f x : Behavior}
    (hf : CodeTypedCover (.arrow a b) f) (hx : CodeTypedCover a x) :
    CodeTypedCover b (Behavior.app f x) := by
  intro c hc
  obtain ⟨tx, rfl⟩ := exists_code_rep x
  let c1 : Observation.Context := c.compose (.appLeft .hole tx)
  have h1 (u : Behavior) : c1.act u = c.act (Behavior.app u (ofCode tx)) := by
    rw [Observation.Context.act_compose]
    rfl
  obtain ⟨u, hu, huf, hcu⟩ := hf c1 (by rwa [h1])
  rw [h1] at hcu
  obtain ⟨tu, htu⟩ := exists_code_rep (u.denote Fin.elim0)
  let c2 : Observation.Context := c.compose (.appRight tu .hole)
  have h2 (v : Behavior) : c2.act v = c.act (Behavior.app (u.denote Fin.elim0) v) := by
    rw [Observation.Context.act_compose, ← htu]
    rfl
  obtain ⟨v, hv, hvx, hcv⟩ := hx c2 (by rwa [h2])
  rw [h2] at hcv
  exact ⟨.app u v, .app hu hv, app_mono huf hvx, hcv⟩

/-- Application rule for fixed points: at codes `a -> b` and `a` whose
payload slots are positive, applying a fixed point at `a -> b` to a fixed
point at `a` gives a fixed point at `b`. -/
theorem codeRaw_fixed_app {n : Nat} {a b : Code n} (hab : Code.Positive (.arrow a b))
    (ha : Code.Positive a) {f x : Behavior}
    (hf : app (codeRaw (.arrow a b)) f = f) (hx : app (codeRaw a) x = x) :
    app (codeRaw b) (app f x) = app f x :=
  codeRaw_fixes_of_typedCover
    (((codeRaw_fixed_iff _ hab f).mp hf).app ((codeRaw_fixed_iff _ ha x).mp hx))

/-- The application rule on cast outputs: at codes `a -> b` and `a` whose
payload slots are positive, the cast at `b` fixes `T f (S x)`, where `T`
and `S` are the casts at `a -> b` and `a`. -/
theorem codeRaw_app_fixed {n : Nat} {a b : Code n} (hab : Code.Positive (.arrow a b))
    (ha : Code.Positive a) (f x : Behavior) :
    app (codeRaw b) (app (app (codeRaw (.arrow a b)) f) (app (codeRaw a) x)) =
      app (app (codeRaw (.arrow a b)) f) (app (codeRaw a) x) :=
  codeRaw_fixes_of_typedCover ((codeRaw_typedCover _ hab f).app (codeRaw_typedCover _ ha x))

end Hstar.Hereditary
