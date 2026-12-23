module

public import Hstar.KappaDomain.Basic
public import Hstar.KappaDomain.Extensional
public import Hstar.KappaDomain.Separated
public import Hstar.KappaDomain.Types

/-!
# Scott's P(kappa) domain and kappa-separated type semantics

Umbrella module re-exporting:
- `Hstar.KappaDomain.Basic`: `KappaCard`, strictly-increasing coding bijection,
  `P(κ)`, exact `β`-reduction, SKJ combinators, and `app Y f = lfp (app f)`.
- `Hstar.KappaDomain.Extensional`: Scott's extensional closure retract `E` and
  nontrivial `β η` model `ExtDomain`.
- `Hstar.KappaDomain.Separated`: `IsKappaSep`, extension theorem `extFun`,
  characteristic functions `chiFun`, `EQ`, `FORALL`, extensional `EPS`, and
  `Quot` (`quot_sound`, `quot_lift`, `isKappaSep_quotSet`).
- `Hstar.KappaDomain.Types`: Scott `Nat`, `restrictOp` with exact typed
  `funext`, `piSet` closure, counterexamples to naive `RESTRICT χ_A` and
  untagged ambient union `U`, `chiFamily`, and `TarskiUniverse`.
-/
