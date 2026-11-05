/-! # `lake test` driver

Builds every target and checks that imports are minimal: `lake shake`
reports any import that contributes nothing, and any constant used through
a transitive import that should be imported directly. Fix reported imports
with `lake shake Hstar Search.Main --fix`, then rebuild.
-/

def steps : List (String × Array String) :=
  [("build library", #["build"]),
   ("build search executable", #["build", "pairSearch"]),
   ("check imports (Hstar)", #["shake", "Hstar"]),
   ("check imports (Search)", #["shake", "Search.Main"])]

def run (label : String) (args : Array String) : IO Bool := do
  IO.println s!"== {label}: lake {" ".intercalate args.toList}"
  let child ← IO.Process.spawn { cmd := "lake", args }
  let code ← child.wait
  if code != 0 then
    IO.eprintln s!"FAILED ({code}): {label}"
  return code == 0

def main : IO UInt32 := do
  let mut ok := true
  for (label, args) in steps do
    ok := (← run label args) && ok
  if !ok then
    IO.eprintln "Imports can be fixed with: lake shake Hstar Search.Main --fix"
  return if ok then 0 else 1
