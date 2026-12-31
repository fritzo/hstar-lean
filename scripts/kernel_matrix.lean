import Hstar.KernelQuote.FiniteKernel
import Lean

/-! A diagnostic replay of both sides of a compiled finite comparison. -/

open Lean Hstar.KernelQuote
open Hstar.KernelQuote.Table

/-- Look for the unsaturated J supplied as a marker, treating the literal
divergent loop as failure. Timeout or an unexpected head gives no answer. -/
def hit : Nat → Hstar.Term → List Hstar.Term → Option Bool
  | 0, _, _ => none
  | n+1, t, args =>
    if t == .bottom then some false else
    match t, args with
    | .app x y, _ => hit n x (y :: args)
    | .k, x :: _ :: xs => hit n x xs
    | .s, f :: g :: x :: xs => hit n f (x :: .app g x :: xs)
    | .j, [] => some true
    | .j, x :: y :: xs => do
      let a ← hit n x xs
      let b ← hit n y xs
      return a || b
    | _, _ => none

def evaluate (c : Classifier) (x y : Hstar.Term) (width : Nat) : Option Bool := do
  let .nle l r := c.ask x y | none
  let mut result := false
  for t in List.finRange width do
    let a ← hit 12000 (Table.read l t) [.j]
    let b ← hit 12000 (Table.read r t) [.j]
    result := result || (a && !b)
  return result

def replayTable {n m : Nat} (A : Fin n → Bits m) (verbose := true) : IO Unit := do
  let B := fun y x => A x y
  let width := (entries A (compact A) (compact B)).dedup.length
  let c := compiler A
  if verbose then IO.println s!"{n} proofs, {m} goals, {width} distinct positive patterns"
  if verbose then IO.println s!"questions on proofs {minimum A}, questions on goals {minimum B}"
  for x in List.finRange n do
    let ans := List.ofFn (A x)
    if verbose then IO.println s!"{x} gives {ans}"
    for y in List.finRange m do
      let result := evaluate c (literal A x) (literal B y) width
      unless result == some (A x y) do
        throw (IO.userError s!"at ({x},{y}), expected {A x y}, got {result}")

#eval show CoreM Unit from do
  let t := mkConst ``True
  let h := mkConst ``True.intro
  let firstProof := Expr.lam `x t (.bvar 0) .default
  let secondProof := Expr.lam `y t (.bvar 0) .default
  let proofs := [h, .mdata {} h, firstProof, secondProof, mkConst ``Nat.zero]
  let types := [t, ← mkArrow t t, mkConst ``False, Expr.letE `p (.sort .zero) t (.bvar 0) false]
  let goals := types.map fun ty => (⟨`Trial.matrix, [], ty⟩ : ConstantVal)
  let A := acceptMatrix (← getEnv).toKernelEnv 10000000 4096 proofs.get goals.get
  let rows := Array.ofFn fun x => Array.ofFn (A x)
  let cached := fun (x : Fin proofs.length) (y : Fin goals.length) => (rows.getD x.val #[]).getD y.val false
  replayTable (n := proofs.length) (m := goals.length) cached
  -- Three distinct propositions with one proof each. Omitting a probe now
  -- maps a successful input to BOT. A test for convergence alone would fail.
  let disj := mkApp2 (mkConst ``Or) t t
  let third := mkApp3 (mkConst ``Or.inl) t t h
  let ps := [h,firstProof,third]
  let gs := [t, ← mkArrow t t, disj].map fun ty => (⟨`Trial.three, [], ty⟩ : ConstantVal)
  let raw := acceptMatrix (← getEnv).toKernelEnv 10000000 4096 ps.get gs.get
  let bits := Array.ofFn fun x => Array.ofFn (raw x)
  let D := fun (x : Fin ps.length) (y : Fin gs.length) =>
    (bits.getD x.val #[]).getD y.val false
  for x in List.finRange ps.length do
    for y in List.finRange gs.length do
      unless D x y == (x.val == y.val) do throwError "expected a diagonal"
  unless (minimum D).length == 2 do throwError "wrong separating size"
  unless (List.finRange ps.length).any (fun k => literal D k == .bottom) do
    throwError "no proof mapped to BOT"
  replayTable D
  -- Check both degenerate classifiers with no questions.
  replayTable (n := 2) (m := 1) (fun _ _ => false)
  replayTable (n := 1) (m := 2) (fun _ _ => true)

/-- Positive recovery must reflect inclusion as well as equality. -/
def monotoneWidth (A : Fin 3 → Bits 3) : Nat :=
  let xs := List.finRange 3
  let subset := fun (ks : List (Fin 3)) (i j : Fin 3) =>
    ks.all (fun k => !(A i k) || A j k)
  let good := fun ks =>
    xs.all (fun i => xs.all (fun j => !(subset ks i j) || subset xs i j))
  (choose good xs xs.sublists).length

#eval show IO Unit from do
  let mut wins := 0
  for mask in [:512] do
    let A := fun (i j : Fin 3) => mask.testBit (i.val * 3 + j.val)
    let signedWidth := (minimum A).length
    let positiveWidth := monotoneWidth A
    unless signedWidth <= positiveWidth do throw (IO.userError "inconsistent minima")
    if signedWidth < positiveWidth then wins := wins + 1
  IO.println s!"Signed tests save columns on {wins} of 512 matrices."

-- Also exercise the literal evaluator on every 3 by 3 acceptance matrix.
def main (args : List String) : IO Unit := do
  let count := (args[0]?.bind String.toNat?).getD 1
  let offset := (args[1]?.bind String.toNat?).getD 0
  if count == 0 || offset >= count then throw (IO.userError "invalid stride or offset")
  let mut replayed := 0
  for mask in [:512] do
    if mask % count != offset then continue
    let A := fun (i j : Fin 3) => mask.testBit (i.val * 3 + j.val)
    try replayTable A false catch e => throw (IO.userError s!"mask {mask} {e}")
    replayed := replayed + 1
  IO.println s!"{replayed} synthetic matrices passed (offset {offset}, stride {count})"
