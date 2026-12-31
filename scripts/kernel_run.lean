import Hstar.KernelRun.Uniform
import Hstar.Oracle.SpineSK
import Lean

/-! Smoke tests for the native kernel interface and for the tape compiler separately. -/

open Lean Hstar.KernelRun

universe u
theorem wireList {α : Type u} (xs : List α) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

#eval show CoreM Unit from do
  let .thmInfo d ← getConstInfo ``wireList | throwError "missing theorem"
  let g := { d.toConstantVal with name := `Wire.fresh }
  let check := Wire.driver (← getEnv).toKernelEnv 10000000 4096
  let l := Wire.send g d.value
  unless check l do throwError "rejected the proof"
  let junk := Wire.bits (.node (Hstar.KernelQuote.header.put g) .leaf)
  for bad in [l.dropLast,l ++ [true], junk, Wire.send g (mkConst ``True.intro)] do
    if check bad then throwError "accepted invalid request"
  IO.println s!"kernel accepted a {l.length}-bit request and rejected four negative controls"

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
