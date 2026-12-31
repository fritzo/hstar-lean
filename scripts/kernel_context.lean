import Hstar.KernelQuote.Sample
import Lean

/-! A surrounding binder separates two loose indices after host kernel replay. -/

open Lean Hstar.KernelQuote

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
  let a := probes.map (Table.run check (.bvar 0))
  let b := probes.map (Table.run check (.bvar 1))
  IO.println s!"index 0 gives {a}, index 1 gives {b}"
  unless a == [false,false,false] && b == [false,false,true] do
    throwError "unexpected kernel result"
  let goal2 : ConstantVal := { goal with type := (← mkArrow (mkConst ``True)
    (← mkArrow (mkConst ``False) (mkConst ``False))) }
  let two := fun i : Fin 2 =>
    [Sum.inl inner, Sum.inl outer, Sum.inr (if i.val == 0 then goal else goal2)]
  let get := Table.sample check two
  let x := mkConst ``True.intro
  unless get (.bvar 0) == Hstar.Term.app .k .identity do throwError "expected K I"
  unless get (.bvar 1) == .k && get x == .k do throwError "expected K twice"
  unless get (.bvar 2) == .bottom do throwError "expected BOT"
  let single : List Letter := [.inr {goal with type := mkConst ``True}]
  unless Table.run check x single && !(Table.run check (.bvar 1) single) do
    throwError "fresh question should split the shared representation"
  IO.println "two questions give K I, K, K, BOT. A third separates the two K answers."
