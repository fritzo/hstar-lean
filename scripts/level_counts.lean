import Hstar.Oracle.AppliedCofinal

/-!
Count entries in the actual rule lists. A family counts once, irrespective
of its number of substitutions. Equality congruence and signed inference
belong to the deduction judgment and are excluded. The final row counts
the optional shortcut list. Run with lake env lean scripts/level_counts.lean.
-/

open Hstar.Observation.Completion.Reflection
open FirstOrder

#reduce ((Work.core false).length, (Work.core true).length)
#reduce ((Presents.background false).length, (Presents.background true).length)
#reduce ((Applying.Scales.theory false 7).length, (Applying.Scales.theory true 7).length)
#reduce ((Applying.Cofinal.theory false).length, (Applying.Cofinal.theory true).length)
#reduce (Detector.shortcuts ++ Work.Support.signs).length
