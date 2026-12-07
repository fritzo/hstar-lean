module

public import Hstar.A.Basis -- shake: keep
public import Hstar.A.Reduction -- shake: keep
public import Hstar.Archive.AIndexedRewriting -- shake: keep
public import Hstar.Archive.GenericABindCharacterization -- shake: keep
public import Hstar.Archive.PlotkinModel -- shake: keep
public import Hstar.Archive.PlotkinRE -- shake: keep
public import Hstar.Archive.PolynomialDisambiguation -- shake: keep
public import Hstar.Church.TreeRepair -- shake: keep
public import Hstar.ClosureTypeCodes -- shake: keep
public import Hstar.Counterexamples.ALeastnessEnlargement -- shake: keep
public import Hstar.GenericABind.Approximation -- shake: keep
public import Hstar.GenericABind.Basis -- shake: keep
public import Hstar.GenericABind.Complete -- shake: keep
public import Hstar.GenericABind.ConcreteAdequacy -- shake: keep
public import Hstar.GenericABind.ContextualLaws -- shake: keep
public import Hstar.GenericABind.OpenUnit -- shake: keep
public import Hstar.GenericABind.SectionTop -- shake: keep
public import Hstar.Hereditary.CodeReadback -- shake: keep
public import Hstar.Hereditary.CodeUniversal -- shake: keep
public import Hstar.PaperExamples -- shake: keep
public import Hstar.PureSequential -- shake: keep
public import Hstar.SystemF -- shake: keep
public import Hstar.TestingLogic -- shake: keep

/-!
# Entry point for the paper *A Combinator for Types as Closures*

Imports every module cited in Appendix A of `papers/acombinator/main.tex` so
the full paper can be built and kernel-replayed without building unrelated
modules:

```sh
lake build Hstar.Paper
lake env leanchecker --fresh Hstar.Paper
```
-/
