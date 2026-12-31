import Hstar.KernelRun.Uniform
import Hstar.KernelRun.Accelerate
import Hstar.Oracle.SpineSK
import Lean

/-! Replay real declarations through nameless combinator functions. -/
open Lean Hstar.KernelQuote Hstar.KernelRun

universe u
theorem wireList {α : Type u} (xs : List α) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

def size : Program → Nat
  | .var v => nomatch v
  | .const _ => 1
  | .app f x => 1 + size f + size x

def replayTest (name : Lean.Name) : CoreM Unit := do
  let .thmInfo d ← getConstInfo name | throwError "missing theorem"
  let g := { d.toConstantVal with name := `Wire.fresh }
  let s := interface g [d.value]
  let some goal := s.quote g.type | throwError "failed to close goal"
  let some proof := s.quote d.value | throwError "failed to close proof"
  let base := interface g []
  let some header := base.quote g.type | throwError "goal needs proof inputs"
  let added := s.inputs.length - base.inputs.length
  unless weakenProgram^[added] header == goal do throwError "header changed under extension"
  let check := s.replay (← getEnv).toKernelEnv 10000000 4096
  unless check goal proof do throwError "replay failed"
  if check goal goal then throwError "accepted goal as proof"
  if check goal (.const .k) then throwError "accepted bad program"
  let bits := Wire.send goal proof
  let raw := Wire.driver s (← getEnv).toKernelEnv 10000000 4096
  unless raw bits do throwError "wire replay failed"
  for bad in [bits.dropLast,bits ++ [false],Wire.send proof goal,Wire.send goal (.const .k)] do
    if raw bad then throwError "malformed or invalid input accepted"
  IO.println s!"{name} {s.inputs.length} parameters, {size goal} nodes in type, {size proof} in proof, {bits.length} bits"

#eval replayTest ``wireList
#eval replayTest ``Hstar.KernelRun.Native.checks_itself

-- Check syntax and scope independently of typing.
#eval show CoreM Unit from do
  let header : Lean.ConstantVal := ⟨`Tester,[`u,`v],.const `Nat []⟩
  let u := Lean.Level.param `u
  let v := Lean.Level.param `v
  let ty := Lean.Expr.sort (.max (.succ (.imax u v)) u)
  let g := Lean.Expr.const `Nat []
  let x := Lean.Expr.lit (.strVal "hello")
  let y := Lean.Expr.lit (.natVal 1234567)
  let cases : List Lean.Expr := [ty,g,x,y,.lam `x ty (.bvar 0) .implicit,
    .forallE `x ty (.bvar 0) .strictImplicit,.mdata {} x,
    .letE `m g y (.bvar 0) true,.letE `m g y (.bvar 0) false,
    .proj `Prod 1 x,.app (.const `Prod [u,v]) ty]
  let s := interface header cases
  for e in cases do
    let some z := s.quote e | throwError "not closed"
    unless s.decode 512 z == some (canonical e) do throwError "readback failed"
    unless program.check (program.put z) == some z do throwError "bad transport"
    if (s.decode 0 z).isSome then throwError "readback accepted empty budget"
  let invalid : List Lean.Expr := [.bvar 0,.forallE `x ty (.bvar 1) .default,.const `missing [],
    .sort (.param `w),.mvar ⟨`hole⟩,.fvar ⟨`free⟩,.sort (.mvar ⟨`hole⟩),
    .proj `Prod 2 x,.letE `x ty (.bvar 0) x false]
  for e in invalid do
    if (s.quote e).isSome then throwError "bad closure accepted"
  let mk := fun name => Lean.Expr.lam name ty (.bvar 0) .default
  let some a := s.quote (mk `x) | throwError "unbound identity"
  unless s.quote (mk `y) == some a do throwError "sensitive to binder names"
  let proj := fun i => Lean.Expr.lam `x ty (.lam `y ty (.bvar i) .default) .default
  let some first := s.quote (proj 1) | throwError "failed to close outer projection"
  let some second := s.quote (proj 0) | throwError "failed to close inner projection"
  let compare := Hstar.KernelRun.Native.compareLive s 4096
  let some (.nle _ _) := compare first second | throwError "merged distinct binders"
  let some (.nle _ _) := compare second first | throwError "missed reverse separation"
  let some (.eq _ _) := compare a a | throwError "missed reflexivity"
  if (compare a (.const .k)).isSome then throwError "compared an invalid input"
  let expanded := Hstar.QuotedTree.node .leaf (.node (.node .leaf (.node .leaf .leaf))
    (Hstar.KernelQuote.Transport.code .b))
  if (program.check expanded).isSome then throwError "accepted expanded composition"
  IO.println s!"{cases.length} expression roundtrips and {invalid.length} scope rejections"

/-- Skip the outer node, read the next bit, and accept if it is one. -/
def shape : Tape.Controller 2 where
  start := 0
  action i b := if i.val == 0 then .go false .right 1 else .stop b

#eval show IO Unit from do
  let g := Hstar.Term.quoteTree (.node .leaf .leaf)
  let t := Hstar.Term.app (.app shape.verifier g) .k
  unless Hstar.Development.head 200000 t [.j] == some [] do
    throw (IO.userError "expected the compiled machine to return identity")
  IO.println "pure combinator reduction passed on a two-state controller"
