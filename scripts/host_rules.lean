import Hstar.KernelRun.Accelerate
import Hstar.KernelRun.Uniform
import Hstar.Oracle.CompletedOrder
import Lean

/-! Replay signed proofs and export application equations from Lean. -/
open Hstar Hstar.KernelRun Hstar.KernelRun.Native
open Hstar.Observation (Completion)
open Hstar.Observation.Completion.Reflection.Work (Claim)
local infixl:70 " ▹ " => Term.app

namespace Export

local infixl:70 " ⋆ " => Hstar.KernelQuote.Transport.applyCode

abbrev Steps := List (Nat × List QuotedTree)

/-- One reduction in the nine-rule theory. The instruction numbers refer to
reflexivity (2), transitivity (4), congruence (5), substitution (20) and
constant application (21). The verifier checks the whole stream independently. -/
def redex : QuotedTree → Option (QuotedTree × Steps)
  | (.node .leaf .leaf) ⋆ x ⋆ y =>
    some (x, [(21,[x,y])])
  | .leaf ⋆ f ⋆ g ⋆ x =>
    some (f ⋆ x ⋆ (g ⋆ x), [(20,[f,g,x])])
  | f ⋆ x => do
    if let some (a,p) := redex f then
      return (a ⋆ x, (5,[f,a,x,x]) :: (p ++ [(2,[x])]))
    let (y,p) ← redex x
    return (f ⋆ y, (5,[f,f,x,y]) :: (2,[f]) :: p)
  | _ => none

def derive (goal : QuotedTree) : Nat → QuotedTree → Option Steps
  | 0, _ => none
  | fuel+1, a => do
    if a = goal then return [(2,[a])]
    let (b,w) ← redex a
    if b = goal then return w
    return (4,[a,b,goal]) :: (w ++ (← derive goal fuel b))

open Lean Hstar.KernelQuote

/-- The entries are the independent argument slots of a Horn rule. -/
private def port (xs : Array Lean.Expr) (e : Lean.Expr) : Option Lean.Expr := do
  let con := mkApp (mkConst ``Hstar.Expr.const) (mkConst ``Nat)
  let ap := mkApp2 (mkApp (mkConst ``Hstar.Expr.app) (mkConst ``Nat))
  match e with
  | .fvar _ => return mkApp2 (mkConst ``Hstar.Expr.var) (mkConst ``Nat) (mkNatLit (← xs.idxOf? e))
  | .app (.app (.const n _) f) x =>
    let u ← port xs f
    let v ← port xs x
    if n == ``Completion.app then return ap u v
    guard (n == ``Completion.comp)
    return ap (ap (mkApp con (mkConst ``Hstar.Term.b)) u) v
  | .app (.const n _) t =>
    guard (n == ``Completion.embed && t.isAppOfArity ``Hstar.Algebra.denote 3)
    guard (!t.appArg!.hasFVar)
    return mkApp con t.appArg!
  | _ => none

def rule (a b : Open) : Law := ⟨[],.eq a b⟩

/-- Propose an equation from the replayed header. The two checks below
establish the meaning of the proposal and its derivability separately. -/
elab "equation% " thm:ident : term => do
  let name ← resolveGlobalConstNoOverload thm
  let .thmInfo th ← getConstInfo name | throwError "expected theorem"
  let g := {th.toConstantVal with name := `Rule.fresh}
  let s := interface g [th.value]
  let some t := s.quote g.type | throwError "goal not closed"
  let some p := s.quote th.value | throwError "proof not closed"
  unless s.replay (← getEnv).toKernelEnv 100000000 4096 t p do throwError "replay failed"
  let some e := s.decode 4096 t | throwError "no header"
  Meta.forallTelescope e fun xs body => do
    for x in xs do
      unless (← Meta.inferType x).isConstOf ``Completion do throwError "unsupported binder"
    let some (ty,a,b) := body.eq? | throwError "expected equality"
    unless ty.isConstOf ``Completion do throwError "unsupported type"
    let some u := port xs a | throwError "unsupported left hand side {a}"
    let some v := port xs b | throwError "unsupported right hand side {b}"
    return mkApp2 (mkConst ``rule) u v

open Hstar.Observation.Completion.Reflection.Work.Signed (Conservative)

def proof (c : Law) : List QuotedTree := Id.run do
  let .eq a b := c.output | return []
  let enc := fun t => Reg.get (parameters c.forward.count) (lower t)
  let some steps := derive (enc b) 128 (enc a) | return []
  return [Native.trace steps]

theorem certified (c : Law) (h : validate Native.head c.plans (proof c) = true) :
    Conservative Head.rules [c.family] := admit_rule h

noncomputable def meaning (xs : List Completion) : Open → Completion
  | .var i => xs[i]?.getD ⊥
  | .const t => Completion.embed (Algebra.denote t)
  | .app f x => Completion.app (meaning xs f) (meaning xs x)

def states (c : Law) (xs : List Completion) : Prop :=
  if c.output.width > xs.length then False else match c.inputs, c.output with
  | [], .eq a b => meaning xs a = meaning xs b
  | _, _ => False

def composition : Law := equation% Completion.comp_apply
def exchange : Law := equation% Completion.tran_apply
def copy : Law := equation% Completion.copy_apply

/-- The source proofs must typecheck at the reconstructed meanings. -/
theorem composition_meaning (f g x : Completion) : states composition [f,g,x] :=
  Completion.comp_apply f g x
theorem exchange_meaning (f g x : Completion) : states exchange [f,g,x] :=
  Completion.tran_apply f g x
theorem copy_meaning (f x : Completion) : states copy [f,x] := Completion.copy_apply f x

#eval show IO Unit from do
  for (name,c) in [("composition",composition),("exchange",exchange),("copy",copy)] do
    let [w] := proof c | throw (IO.userError "missing proof")
    IO.println s!"{name} {Horn.number w} instructions, {(Wire.bits w).length} bits"
  if validate Native.head exchange.plans (proof composition) then
    throw (IO.userError "wrong equation accepted")

-- Kernel reduction checks the actual generated certificates.
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
theorem composition_safe : Conservative Head.rules [composition.family] :=
  certified composition (by decide +kernel)
theorem exchange_safe : Conservative Head.rules [exchange.family] :=
  certified exchange (by decide +kernel)
theorem copy_safe : Conservative Head.rules [copy.family] :=
  certified copy (by decide +kernel)

end Export

open Hstar.KernelRun.Horn

def testProof (g : Claim) (w : QuotedTree) : Bool :=
  let m := checker (compile head)
  m.loop.run 50000 (Reg.get (.node (evidence g) w) m.init)

def separate (x : Term) : QuotedTree :=
  let a := Term.top
  let b := Term.bottom
  let f := Term.k ▹ a
  let g := Term.k ▹ b
  let steps : List (Nat × List Term) := [(23,[f,g,x]),(7,[a,b,f ▹ x,g ▹ x]),(24,[]),
    (3,[f ▹ x,a]),(21,[a,x]),(3,[g ▹ x,b]),(21,[b,x])]
  Native.trace (steps.map fun (i,l) => (i, l.map code)) (push 0 (fact (.le f g)) .leaf)

#eval show IO Unit from do
  let x := Term.j
  let some steps := Export.derive (code x) 2 (code (.identity ▹ x)) |
    throw (IO.userError "identity certificate missing")
  let h := Native.trace steps
  let k := separate x
  let a := Claim.eq (.identity ▹ x) x
  let b := Claim.nle (.k ▹ Term.top) (.k ▹ Term.bottom)
  unless testProof a h do throw (IO.userError "identity proof failed")
  unless testProof b k do throw (IO.userError "contrapositive proof failed")
  for (p,w) in [(a,k),(b,h),(a,.leaf),(a,.node .leaf h),(b,.node .leaf k),
      (.eq (.identity ▹ x) .s,h),(.nle (.k ▹ Term.bottom) (.k ▹ Term.top),k)] do
    if testProof p w then throw (IO.userError "unexpected acceptance")
  IO.println s!"{(compile head).length} compiled rules, 2 proofs, 7 rejections"
  IO.println s!"proof tree bits: {(Wire.bits h).length}, {(Wire.bits k).length}"
