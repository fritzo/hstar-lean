import Hstar.KernelQuote.Inventory
import Hstar.KernelQuote.Replay
import Lean

/-!
Real proof bodies pass through finite SKJ terms and back into the host kernel.
Run with `lake env lean scripts/kernel_quote.lean`.
-/

open Lean Hstar.KernelQuote

universe u

theorem replayMap {α : Type u} (xs : List α) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem replayLambda (p q : Prop) : p → q → p := fun x _ => x

def replayOne (n : Name) : CoreM Unit := do
  let .thmInfo d ← getConstInfo n | throwError "expected theorem"
  let goal : ConstantVal := { d.toConstantVal with name := `Replay.newTheorem }
  let check := replay (← getEnv).toKernelEnv 10000000 4096 goal
  let good := expr.term d.value
  unless check good do throwError "kernel rejected {n}"
  if check (expr.term (mkConst ``True.intro)) then throwError "wrong proof accepted"
  if check .s then throwError "malformed code accepted"
  if check (expr.term (.const goal.name [])) then throwError "self-reference accepted"
  IO.println s!"{n} replayed, three negative controls passed"

#eval show CoreM Unit from do
  replayOne ``replayLambda
  replayOne ``replayMap
  let entries ← [``Nat, ``Nat.succ, ``Nat.rec, ``Quot, ``replayMap].mapM getConstInfo
  unless (inventory.decode (inventory.term entries)).isSome do throwError "invalid snapshot"
  IO.println "recovered inductive, constructor, recursor, quotient and theorem"
