/-! # `lake test` driver

Builds every target and checks that imports are minimal: `lake shake`
reports any import that contributes nothing, and any constant used through
a transitive import that should be imported directly. Fix reported imports
with `lake shake Hstar.Mod --fix` (or `lake test -- --fix-imports`), then
rebuild. Finally checks that `Test/Headlines/` still pins every headline
statement and axiom list, and runs the environment linters in `Test/Lint.lean`.
Mathlib's syntax linters run during every build via `linter.mathlibStandardSet`
in `lakefile.toml`.
-/

partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for entry in (← dir.readDir) do
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectLeanFiles p)
    else if p.extension == some "lean" then
      out := out.push p
  return out

def pathToModule (p : System.FilePath) : String :=
  let noExt := p.withExtension ""
  ".".intercalate noExt.components

def writeAllHstar (mods : Array String) : IO Unit := do
  let imports := "\n".intercalate (mods.toList.map ("public import " ++ ·))
  let content := s!"module\n\n{imports}\n"
  let target : System.FilePath := "Test/AllHstar.lean"
  let unchanged ←
    if ← target.pathExists then
      pure ((← IO.FS.readFile target) == content)
    else
      pure false
  if !unchanged then
    IO.FS.writeFile target content

def run (label cmd : String) (args : Array String) (displayArgs : Option String := none) : IO Bool := do
  let shown := displayArgs.getD (" ".intercalate args.toList)
  IO.println s!"== {label}: {cmd} {shown}"
  let child ← IO.Process.spawn { cmd, args }
  let code ← child.wait
  if code != 0 then
    IO.eprintln s!"FAILED ({code}): {label}"
  return code == 0

def main (cliArgs : List String) : IO UInt32 := do
  let mods := (← collectLeanFiles "Hstar").map pathToModule |>.qsort (· < ·)
  if cliArgs == ["--fix-imports"] then
    let shakeArgs := #["shake", "--force", "--fix"] ++ mods ++ #["Search.Main"]
    let ok ← run "fix imports" "lake" shakeArgs (some s!"shake --force --fix <{mods.size} Hstar modules> Search.Main")
    return if ok then 0 else 1
  writeAllHstar mods
  let steps : List (String × String × Array String × Option String) :=
    [("build library", "lake", #["build"], none),
     ("test A lowering", "lake", #["env", "lean", "Test/ALowering.lean"], none),
     ("test intersection lowering", "lake", #["env", "lean", "Test/IntersectionLowering.lean"], none),
     ("build search executable", "lake", #["build", "pairSearch"], none),
     ("check headline statements and axioms", "lake", #["build", "Headlines"], none),
     ("run environment linters", "lake", #["build", "Lint"], none),
     ("check imports", "lake", #["shake", "--force"] ++ mods ++ #["Search.Main"],
      some s!"shake --force <{mods.size} Hstar modules> Search.Main")]
  let mut ok := true
  for (label, cmd, args, disp) in steps do
    ok := (← run label cmd args disp) && ok
  if !ok then
    IO.eprintln "Fix imports: lake shake Hstar.Mod --fix (or lake test -- --fix-imports)"
  return if ok then 0 else 1
