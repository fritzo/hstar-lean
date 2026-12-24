module

public import Hstar.KappaDomain.Basic
public import Hstar.KappaDomain.Extensional
public import Hstar.KappaDomain.Separated
public import Hstar.KappaDomain.Types
public import Hstar.KappaDomain.Combinators
public import Hstar.KappaDomain.ExtBasic
public import Hstar.KappaDomain.ExtChoice
public import Hstar.KappaDomain.ExtCodes
public import Hstar.KappaDomain.ExtFixed
public import Hstar.KappaDomain.ExtInductiveProp
public import Hstar.KappaDomain.ExtJoin
public import Hstar.KappaDomain.ExtLogic
public import Hstar.KappaDomain.ExtOrder
public import Hstar.KappaDomain.ExtRules
public import Hstar.KappaDomain.ExtScott
public import Hstar.KappaDomain.ExtSeparated
public import Hstar.KappaDomain.ExtTrees
public import Hstar.KappaDomain.ExtTypes
public import Hstar.KappaDomain.InductiveProp
public import Hstar.KappaDomain.ObsCompletion
public import Hstar.KappaDomain.ObsConservativity
public import Hstar.KappaDomain.ObsDuplication
public import Hstar.KappaDomain.ObsFixed
public import Hstar.KappaDomain.ObsOrder
public import Hstar.KappaDomain.ObsProbe
public import Hstar.KappaDomain.ObsQuot
public import Hstar.KappaDomain.ObsReflection
public import Hstar.KappaDomain.ObsSyntax
public import Hstar.KappaDomain.Rules
public import Hstar.KappaDomain.Scott
public import Hstar.KappaDomain.Trees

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
- The `Ext` modules lift data, dependent functions, inductive predicates,
  universe codes and typed rules to closed graphs. `ExtOrder` and `ExtFixed`
  distinguish reflection and leastness from stronger, invalid rules.
- The `Obs` modules give the contextual quotient by non-bottom convergence,
  its union completion, and tests of reflection, duplication, fixed-point
  uniqueness and conservativity under extension of the language.
-/
