import Hstar.KernelRun.Uniform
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

#eval show CoreM Unit from do
  let .thmInfo d ← getConstInfo ``wireList | throwError "missing theorem"
  let g := { d.toConstantVal with name := `Wire.fresh }
  let s := interface g [d.value]
  let some goal := s.quote g.type | throwError "failed to close goal"
  let some proof := s.quote d.value | throwError "failed to close proof"
  let check := s.replay (← getEnv).toKernelEnv 10000000 4096
  unless check goal proof do throwError "replay failed"
  if check goal goal then throwError "accepted goal as proof"
  if check goal (.const .k) then throwError "accepted bad program"
  let bits := Wire.send goal proof
  let raw := Wire.driver s (← getEnv).toKernelEnv 10000000 4096
  unless raw bits do throwError "wire replay failed"
  for bad in [bits.dropLast,bits ++ [false],Wire.send proof goal,Wire.send goal (.const .k)] do
    if raw bad then throwError "malformed or invalid input accepted"
  let ty := Lean.Expr.sort .zero
  let mk := fun name => Lean.Expr.lam name ty (.bvar 0) .default
  let some a := s.quote (mk `x) | throwError "unbound identity"
  unless s.quote (mk `y) == some a do throwError "sensitive to binder names"
  if (s.quote (.bvar 0)).isSome then throwError "accepted a loose variable"
  IO.println s!"{s.inputs.length} parameters, {size goal} nodes in type, {size proof} in proof"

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
