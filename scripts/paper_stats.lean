/- Run from the repository root with `lake env lean --run scripts/paper_stats.lean`. -/
import Lean
import Hstar.A.Leastness
import Hstar.A.Definable
import Hstar.A.ConstructorProgram

open Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def atomCounts : Hstar.Term → Nat × Nat × Nat
  | .s => (1, 0, 0)
  | .k => (0, 1, 0)
  | .j => (0, 0, 1)
  | .app f x =>
    let (sf, kf, jf) := atomCounts f
    let (sx, kx, jx) := atomCounts x
    (sf + sx, kf + kx, jf + jx)

/-- Visit the types and bodies of actual kernel declarations, including
private proofs. Inductive declarations also reference their constructors. -/
private partial def dependencies (env : Environment) (root : Name) : IO NameSet := do
  let mut pending := [root]
  let mut seen : NameSet := {}
  while let decl :: rest := pending do
    pending := rest
    unless seen.contains decl do
      seen := seen.insert decl
      let some info := env.find? decl |
        throw (IO.userError s!"missing dependency {decl}")
      pending := info.type.getUsedConstants.toList ++ pending
      if let some value := info.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      if let .inductInfo val := info then
        pending := val.ctors ++ pending
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Hstar.ALeastness }] {}
  let decls ← dependencies env `Hstar.Observation.Behavior.a_tfae
  let mut modules : NameSet := {}
  for decl in decls do
    if let some idx := env.getModuleIdxFor? decl then
      let name := env.header.moduleNames[idx.toNat]!
      if (`Hstar).isPrefixOf name then
        modules := modules.insert name
  let mut lines := 0
  for name in modules do
    let path := String.intercalate "/" (name.toString.splitOn ".") ++ ".lean"
    let contents ← IO.FS.readFile path
    lines := lines + (contents.splitOn "\n").length - 1
  IO.println s!"a_tfae references declarations in {modules.toArray.size} Hstar files ({lines} source lines)"
  let (s, k, j) := atomCounts Hstar.Term.aConstructorBody
  let leaves := s + k + j
  IO.println s!"A: S={s}, K={k}, J={j}, atoms={leaves}, applications={leaves - 1}, total={2 * leaves - 1}"
  let (s, k, j) := atomCounts Hstar.ASimple.term
  let leaves := s + k + j
  IO.println s!"type-raising seed A: S={s}, K={k}, J={j}, atoms={leaves}, applications={leaves - 1}, total={2 * leaves - 1}"
  let (s, k, j) := atomCounts Hstar.AConstructor.term
  let leaves := s + k + j
  IO.println s!"flat width-loop A: S={s}, K={k}, J={j}, atoms={leaves}, applications={leaves - 1}, total={2 * leaves - 1}"
