/-! # `lake test` driver

Builds every target and checks that imports are minimal: `lake shake`
reports any import that contributes nothing, and any constant used through
a transitive import that should be imported directly. Fix reported imports
with `lake shake Hstar Search.Main --fix`, then rebuild. Finally checks that
the generated `doc/module-index.md` is current and that `Test/Headlines.lean`
still pins every headline statement and axiom list, and runs the
environment linters in `Test/Lint.lean`. Mathlib's syntax linters run during
every build via `linter.mathlibStandardSet` in `lakefile.toml`.
-/

def steps : List (String × String × Array String) :=
  [("build library", "lake", #["build"]),
   ("test A lowering", "lake", #["env", "lean", "Test/ALowering.lean"]),
   ("test intersection lowering", "lake", #["env", "lean", "Test/IntersectionLowering.lean"]),
   ("build search executable", "lake", #["build", "pairSearch"]),
   ("check headline statements and axioms", "lake", #["build", "Headlines"]),
   ("run environment linters", "lake", #["build", "Lint"]),
   ("check imports", "lake", #["shake", "Hstar", "Search.Main"]),
   ("check module index", "python3", #["scripts/module_index.py", "--check"])]

def run (label cmd : String) (args : Array String) : IO Bool := do
  IO.println s!"== {label}: {cmd} {" ".intercalate args.toList}"
  let child ← IO.Process.spawn { cmd, args }
  let code ← child.wait
  if code != 0 then
    IO.eprintln s!"FAILED ({code}): {label}"
  return code == 0

def main : IO UInt32 := do
  let mut ok := true
  for (label, cmd, args) in steps do
    ok := (← run label cmd args) && ok
  if !ok then
    IO.eprintln "Fix imports: lake shake Hstar Search.Main --fix; index: python3 scripts/module_index.py"
  return if ok then 0 else 1
