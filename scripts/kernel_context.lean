import Hstar.KernelQuote.Realization
import Lean

/-! A surrounding binder separates two loose indices after host kernel replay. -/

open Lean Hstar.KernelQuote

def runWord (check : Expr → ConstantVal → Bool) (x : Expr) : List Letter → Bool
  | [] => false
  | .inr g :: w => w.isEmpty && check x g
  | .inl f :: w => runWord check (f.fill x) w

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let check := fun p g => accepts env 10000000 4096 g p
  let outer := Frame.lamBody `h (mkConst ``True) .default
  let inner := Frame.lamBody `i (mkConst ``False) .default
  let goal : ConstantVal := ⟨`Replay.test, [], ← mkArrow (mkConst ``True)
    (← mkArrow (mkConst ``False) (mkConst ``True))⟩
  let probes : List (List Letter) :=
    [[.inr goal], [.inl inner, .inr goal], [.inl inner, .inl outer, .inr goal]]
  for w in probes do
    unless (letter.list.decode (letter.list.term w)).isSome do throwError "bad word"
  let a := probes.map (runWord check (.bvar 0))
  let b := probes.map (runWord check (.bvar 1))
  IO.println s!"index 0 gives {a}, index 1 gives {b}"
  unless a == [false,false,false] && b == [false,false,true] do
    throwError "unexpected kernel result"
