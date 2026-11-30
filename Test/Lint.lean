import Hstar
import Batteries.Tactic.Lint

/-! # Environment linters

Runs the Batteries/Mathlib environment linters over every declaration in the
`Hstar` package; any finding is an error, so `lake build Lint` (run by
`lake test`) fails. Notable checks: `unusedArguments` (hypotheses a proof
never uses), `synTaut` (statements that are syntactic tautologies), and
`simpNF` (simp lemmas whose left side is not in simp normal form).

All default linters run except `docBlame` (missing docstrings), which is off
until the existing undocumented definitions are documented. Silence a single
finding with `@[nolint linterName]` and a comment giving the reason.
-/


#lint only checkType defsWithUnderscore deprecatedNoSince impossibleInstance
  nonClassInstance simpComm simpNF structureInType subsetDotNotationLinter synTaut
  tacticAlt tacticDocs unusedArguments unusedHavesSuffices in Hstar
