# Zero tests on recursion and masks

The nonzero detector commutes with least fixed points. A mask
applied once detects failure of strictness, twice detects nonzero
programs, and three times always gives the greatest program.
These laws hold on the completion. The [native blocks](../Hstar/Oracle/WorkNativeMenu.lean)
use no proof predicates.

## Notation

Write `BOT,TOP` for the least and greatest programs, `I` for identity,
`K x` for the constant at `x`, `J` for join, also written `⊔`,
`B` for composition, also written `∘`, `V` for least closure,
and `Y` for least fixed point. Let `DIV BOT = BOT` and
`DIV x = TOP` for all other inputs. Put

    D = B DIV        D f x = DIV (f x)
    M = J ∘ D        M f g = D f ⊔ g

Here `D` is named `DETECT` in the export. It retains exactly the
support of a program, the inputs with nonzero output. Use `L f = V f ∘ f`
and `R f = f ∘ V f` for the [two recursion closures](recursion-closures.md).

## Closed equations

[WorkSupportGround](../Hstar/Oracle/WorkSupportGround.lean) gives
two blocks whose terms have no variables. The first describes
postcomposition by the detector. The second describes masks.

    detector
      Closure D
      Y ∘ D = DIV ∘ Y
      D ∘ L = D
      D ∘ R = D
      V ∘ D = J I ∘ D
      D ∘ V = J DIV ∘ D
      D ∘ J = J DIV ∘ DIV

    iteration
      Y ∘ M = D
      D ∘ M = D ∘ J
      M ∘ M = K (J DIV) ⊔ DIV
      M ∘ M ∘ M = TOP
      Y M = TOP

The key to the [fixed point equation](../Hstar/Oracle/WorkSupport.lean)
is `Y f = BOT` exactly when `f BOT = BOT`. If `f` is non-strict,
`D f` already sends the least input to the greatest. To see why
`D ∘ R = D`, at a zero of `f` the closure `V f` fixes that input.
Elsewhere `f ≤ R f` suffices. The same argument covers all
intermediate bodies, including `L f`.

For masks, testing `M f` for equality with `TOP` amounts to testing
`D f` at the least input. Applying the same test to `M (M f)`
checks whether `D f` itself is nonzero. Finally `M f` is always
above identity, so [three steps suffice](../Hstar/Oracle/WorkSupportMask.lean).
[Support.sharp](../Hstar/Oracle/WorkSupportSquare.lean) checks
`M (M BOT) ≠ TOP`.

## Local alternatives

[WorkSupportRules](../Hstar/Oracle/WorkSupportRules.lean) can also
fire on applications without all the closed compositions. Here
`NStrict` means failure to send `BOT` to itself, `≤` is order,
`≰` is explicit failure of order and a double arrow denotes two rules.

    post
      D f = DIV ∘ f
      Y (DIV ∘ f) = DIV (Y f)
      V (DIV ∘ f) = I ⊔ (DIV ∘ f)
      DIV ∘ (V f) = DIV ⊔ (DIV ∘ f)
      DIV ∘ (L f) = DIV ∘ f
      DIV ∘ (R f) = DIV ∘ f
      f ≤ g, g ≤ R f    ⇒ DIV ∘ g = DIV ∘ f

    signs
      M f = TOP         ↔ NStrict f
      M (M f) = TOP     ↔ f ≰ BOT

    compare
      M g ≤ M f         ↔ g ≤ DIV ∘ f
      M g ≰ M f         ↔ g ≰ DIV ∘ f

The last block bypasses the shared [sequent on zero tests](working-logic.md).
Its second pair can be obtained by contraposition of the first.
The [two negative replays](working-replays.md) are controls for whether
the explicit shortcut saves an intermediate in a particular database.

```sh
lake build Hstar.Oracle.WorkNativeMenu
lake env leanchecker Hstar.Oracle.WorkSupportGround Hstar.Oracle.WorkSupportRules
```
