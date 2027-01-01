import Hstar.Diffusion.LeafEdit
import Hstar.KernelRun.Uniform
import Hstar.KernelRun.LeanEquality
import Hstar.KernelQuote.Cases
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

-- Equal propositions can have incompatible raw proof requests.
theorem through (p : Prop) (h : p) : p := h

theorem duplicateTrue : True = (True ∧ True) :=
  propext ⟨fun h => ⟨h,h⟩, And.left⟩

theorem transportedTrue : True ∧ True := Eq.mp duplicateTrue True.intro

#eval show CoreM Unit from do
  let .thmInfo d ← getConstInfo ``transportedTrue | throwError "missing proof"
  let h : Lean.ConstantVal := ⟨`Wire.fresh,[],mkConst ``True⟩
  let t := mkConst ``True.intro
  let call := fun g w => mkApp2 (mkConst ``through) g w
  let s := interface h [d.type,t,d.value,call h.type t]
  let some a := s.quote h.type | throwError "missing first goal"
  let some b := s.quote d.type | throwError "missing second goal"
  let some x := s.quote t | throwError "missing original proof"
  let some y := s.quote d.value | throwError "missing transported proof"
  let ok := s.replay (← getEnv).toKernelEnv 10000000 4096
  unless ok a x && !(ok b x) && !(ok a y) && ok b y do
    throwError "unexpected proof transport verdicts"
  let some callLeft := s.quote (call h.type t) | throwError "missed first application"
  let some bad := s.quote (call d.type t) | throwError "failed to link a closed application"
  let some callRight := s.quote (call d.type d.value) | throwError "missed transported application"
  unless ok a callLeft && !(ok a bad) && !(ok b bad) && ok b callRight do
    throwError "unexpected dependent application verdicts"
  IO.println "equal propositions, distinct replay requests, explicit transport accepted"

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
  let pair := Lean.Expr.app (.const `Prod [u,v]) ty
  let some (.node (.node .leaf _) (.node .leaf _)) :=
    LeanEquality.cut s (fun _ => true) pair | throwError "missed literal application"
  let some (.node .leaf _) := LeanEquality.cut s (fun _ => false) pair
    | throwError "missed quotation block"
  if (LeanEquality.cut s (fun _ => true) (.app pair (.bvar 0))).isSome then
    throwError "literal application accepted an open term"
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

namespace Example

open Hstar (Reduces identity_apply)
local infixl:70 " ▹ " => Hstar.Term.app
local notation "K" => Hstar.Term.k
local notation "I" => Hstar.Term.identity

/-- Compile by behavior. The constant and identity cases need no table. -/
def unary (f : Bool → Bool) : Hstar.Term :=
  if f true = f false then K ▹ Cases.bool.lit (f true)
  else if f true then I else Cases.bool.arrow (fun _ => Cases.bool.lit) f

theorem computes (f : Bool → Bool) :
    Cases.bool.Computes (fun _ => Cases.bool) f (unary f) := by
  intro x
  unfold unary
  split
  · rename_i h
    have e : f true = f x := by cases x; exact h; rfl
    rw [e]
    exact .single (.k ..)
  split
  · rename_i h k
    have e : f x = x := by
      cases x
      · cases a : f false
        · rfl
        exact (h (k.trans a.symm)).elim
      exact k
    rw [e]
    exact identity_apply _
  exact Cases.bool.apply (fun _ => Cases.bool.lit) f x

def endo := Cases.bool.piWith (fun _ => Cases.bool) unary computes

example : endo.lit (fun b => !(!b)) = I := rfl
example : endo.lit (fun b => b && false) = K ▹ (K ▹ I) := rfl

-- A higher-order consumer accepts either a table or the short implementation.
example : Reduces (endo.tab unary ▹ Cases.bool.arrow (fun _ => Cases.bool.lit)
    (fun b => !(!b))) I :=
  Cases.bool.canonicalize (fun _ => Cases.bool) unary computes
    (Cases.bool.apply (fun _ => Cases.bool.lit) (fun b => !(!b)))

example : Reduces (endo.arrow (fun _ => Cases.bool.lit) (fun f => f true) ▹ I) K :=
  endo.apply (fun _ => Cases.bool.lit) (fun f => f true) id

-- Agreeing on the one typed argument does not imply untyped equality.
example : Apart I (K ▹ I) := by
  intro a b
  exact ⟨[K ▹ a,b], ((identity_apply _).app_left _).trans (.single (.k ..)),
    .head (.app_left (.k ..) _) (identity_apply _)⟩

example : Reduces ((Cases.single ()).restrict ▹ I) (K ▹ I) :=
  ((Cases.single ()).restrict_run _).trans ((identity_apply _).app_right _)

#eval show IO Unit from do
  for f in [id,fun b => !(!b),fun b => b && false,fun b => b || true,Bool.not] do
    let full := Cases.bool.arrow (fun _ => Cases.bool.lit) f
    IO.println s!"{f true}/{f false} applications {full.appCount} -> {(unary f).appCount}"

end Example
