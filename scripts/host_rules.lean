import Hstar.KernelRun.Erasure
import Hstar.KernelRun.Monotonicity
import Hstar.Oracle.OpenModel
import Hstar.KernelRun.Uniform
import Hstar.Oracle.CompletedOrder
import Lean

/-! Replay signed proofs and export signed clauses from Lean. -/
open Hstar Hstar.KernelRun Hstar.KernelRun.Native
open Hstar.Observation (Completion)
open Hstar.Observation.Completion.Reflection.Work (Claim)
local infixl:70 " ▹ " => Term.app

namespace Export

local infixl:70 " ⋆ " => Hstar.KernelQuote.Transport.applyCode

abbrev Steps := List (Nat × List QuotedTree)

/-- Match parameter slots against a single tree, sharing repeated parameters. -/
def matchArgs : Open → QuotedTree → List (Nat × QuotedTree) → Option (List (Nat × QuotedTree))
  | .var i, x, env => match env.lookup i with
    | none => some ((i,x) :: env)
    | some y => if x = y then some env else none
  | .const t, x, env => if code t = x then some env else none
  | .app f x, a ⋆ b, env => do matchArgs x b (← matchArgs f a env)
  | _, _, _ => none

abbrev Hints := List (Nat × Law)

/-- Index the unconditional equations following the nine computation rules. -/
def hints (l : List Law) : Hints := Id.run do
  let mut n := (compile Native.head).length
  let mut out := []
  for c in l.drop Native.head.length do
    out := (n,c) :: out
    n := n + c.clauses.length
  return out

def rewriteAt (x : QuotedTree) : Nat × Law → Option (QuotedTree × Steps)
  | (i,⟨[],.eq lhs rhs⟩) => do
    let env ← matchArgs lhs x []
    let σ := fun j => (env.lookup j).getD .leaf
    let n := max (size lhs) (size rhs)
    return (Reg.get (pack n σ) (lower rhs),[(i,List.ofFn fun k : Fin n => σ k.val)])
  | _ => none

/-- Try certified equations, then the two primitive reductions. The verifier
independently checks the rule numbers and all argument assignments. -/
def redex (hs : Hints) (t : QuotedTree) : Option (QuotedTree × Steps) :=
  (hs.findSome? (rewriteAt t)).orElse fun _ =>
    match t with
    | (.node .leaf .leaf) ⋆ x ⋆ y =>
      some (x, [(21,[x,y])])
    | .leaf ⋆ f ⋆ g ⋆ x =>
      some (f ⋆ x ⋆ (g ⋆ x), [(20,[f,g,x])])
    | f ⋆ x => do
      if let some (a,p) := redex hs f then
        return (a ⋆ x, (5,[f,a,x,x]) :: (p ++ [(2,[x])]))
      let (y,p) ← redex hs x
      return (f ⋆ y, (5,[f,f,x,y]) :: (2,[f]) :: p)
    | _ => none

def derive (hs : Hints) (goal : QuotedTree) : Nat → QuotedTree → Option Steps
  | 0, _ => none
  | fuel+1, a => do
    if a = goal then return [(2,[a])]
    let (b,w) ← redex hs a
    if b = goal then return w
    return (4,[a,b,goal]) :: (w ++ (← derive hs goal fuel b))

open Lean Hstar.KernelQuote

/-- Inline selected definitions, applications of lambdas and local definitions
throughout a statement or proof. The input is an existing declaration.
The cache in Core.transform preserves sharing within the traversal. -/
def unfoldShared (defs : Array Name) (e : Lean.Expr) : CoreM Lean.Expr := do
  for n in defs do
    let .defnInfo _ ← getConstInfo n | throwError "expected transparent definition: {n}"
  Core.transform e (pre := fun t => do
    match t with
    | .mdata _ x => return .visit x
    | .letE _ _ x body _ => return .visit (body.instantiate1 x)
    | _ =>
      if t.isHeadBetaTarget then return .visit t.headBeta
      if let some d ← Meta.delta? t defs.contains then return .visit d
      return .continue)
    (post := fun t => return if t.isHeadBetaTarget then .visit t.headBeta else .done t)

-- Erasing a dead binding before checking untrusted syntax can hide an error.
run_meta do
  let env := (← getEnv).toKernelEnv
  let goal : Lean.ConstantVal := ⟨`Rule.fresh,[],mkConst ``True⟩
  let invalid := Lean.Expr.letE .anonymous (mkConst ``Nat) (mkConst ``Bool.true)
    (mkConst ``True.intro) false
  if accepts env 1000000 1024 goal invalid then throwError "invalid binding accepted"
  unless accepts env 1000000 1024 goal (← unfoldShared #[] invalid) do
    throwError "failed to reproduce the unused binding obstruction"

/-- Submit the reduced declaration through the ordinary quotation path. -/
def replay (g : Lean.ConstantVal) (proof : Lean.Expr) : CoreM Lean.Expr := do
  let s := interface g [proof]
  let some t := s.quote g.type | throwError "goal not closed"
  let some p := s.quote proof | throwError "proof not closed"
  unless s.replay (← getEnv).toKernelEnv 100000000 4096 t p do throwError "replay failed"
  let some e := s.decode 4096 t | throwError "no header"
  return e

def reduced (th : TheoremVal) (defs : Array Name) : CoreM Lean.Expr := do
  let g := {th.toConstantVal with name := `Rule.fresh}
  let e ← unfoldShared defs g.type
  let proof ← unfoldShared defs th.value
  let after ← replay {g with type := e} proof
  unless Kernel.isDefEqGuarded (← getEnv) {} g.type after do
    throwError "changed the theorem statement"
  return after

/-- The entries are the independent argument slots of a Horn rule. -/
private def port (xs : Array Lean.Expr) (e : Lean.Expr) : Option Lean.Expr := do
  let con := mkApp (mkConst ``Hstar.Expr.const) (mkConst ``Nat)
  let ap := mkApp2 (mkApp (mkConst ``Hstar.Expr.app) (mkConst ``Nat))
  match e with
  | .fvar _ => return mkApp2 (mkConst ``Hstar.Expr.var) (mkConst ``Nat) (mkNatLit (← xs.idxOf? e))
  | .app (.app (.const n _) f) x =>
    let u ← port xs f
    let v ← port xs x
    guard (n == ``Completion.app)
    return ap u v
  | .app (.const n _) t =>
    guard (n == ``Completion.embed && t.isAppOfArity ``Hstar.Algebra.denote 3)
    guard (!t.appArg!.hasFVar)
    return mkApp con t.appArg!
  | _ => none

/-- The kernel checks the original theorem at the reconstructed interpretation
for all simultaneous assignments of the independent parameter slots. -/
noncomputable def meaning (σ : Nat → Completion) : Open → Completion
  | .var i => σ i
  | .const t => Completion.embed (Algebra.denote t)
  | .app f x => Completion.app (meaning σ f) (meaning σ x)

/-- Interpret the signed rule under a single shared assignment. -/
def holds (σ : Nat → Completion) : Atom → Prop
  | .eq x y => meaning σ x = meaning σ y
  | .le x y => meaning σ x ≤ meaning σ y
  | .nle x y => ¬ meaning σ x ≤ meaning σ y
  | .yes k x => k.read (meaning σ x)
  | .no k x => ¬ k.read (meaning σ x)

def states (c : Law) := ∀ σ, c.inputs.foldr (fun a p => holds σ a → p) (holds σ c.output)

theorem meaning_compact (σ : Nat → Completion) (a : Open) :
    meaning σ (compact a) = meaning σ a := by
  induction a with
  | var | const => rfl
  | app f x i j =>
    rw [compact,meaning,← i,← j]
    cases compact f <;> cases compact x <;> first | rfl | exact (Completion.app_embed ..).symm

theorem states_compact (c : Law) (h : states c) : states c.compact := by
  have e (σ) (a : Atom) : holds σ a.compact = holds σ a := by
    cases a <;> simp only [Atom.compact,holds,meaning_compact]
  simpa only [states,Law.compact,List.foldr_map,Function.comp_def,e] using h

private def literal (xs : Array Lean.Expr) (p : Lean.Expr) : MetaM Lean.Expr := do
  let neg := p.isAppOfArity ``Not 1
  let t := if neg then p.appArg! else p
  let k ← if t.isAppOfArity ``LE.le 4 then pure (if neg then ``Atom.nle else ``Atom.le)
    else if !neg && t.isAppOfArity ``Eq 3 then pure ``Atom.eq
    else throwError "unsupported literal {p}"
  let some a := port xs t.appFn!.appArg! | throwError "unsupported left side in {p}"
  let some b := port xs t.appArg! | throwError "unsupported right side in {p}"
  return mkApp2 (mkConst k) a b

/-- Generate separate declarations so that the kernel can audit the finite
rule independently of its interpretation in the completion. -/
elab "export_rule " id:ident " from " thm:ident "[" ds:ident,* "]" : command => do
  Lean.Elab.Command.liftTermElabM do
    let name ← resolveGlobalConstNoOverload thm
    let .thmInfo th ← getConstInfo name | throwError "expected theorem"
    unless th.levelParams.isEmpty do throwError "expected a monomorphic export"
    let defs ← ds.getElems.mapM fun d => resolveGlobalConstNoOverload d
    let e ← reduced th defs
    Meta.forallTelescope e fun xs body => do
      let mut args := #[]
      let mut premises := #[]
      for x in xs do
        let t ← Meta.inferType x
        if t.isConstOf ``Completion && premises.isEmpty then args := args.push x
        else premises := premises.push (← literal args t)
      let output ← literal args body
      let inputs ← Meta.mkListLit (mkConst ``Atom) premises.toList
      let raw := mkApp2 (mkConst ``Law.mk) inputs output
      let n := (← getCurrNamespace) ++ id.getId
      let domain ← Lean.mkArrow (mkConst ``Nat) (mkConst ``Completion)
      let proof ← Meta.withLocalDeclD `σ domain fun σ => do
        let vals := Array.ofFn fun i : Fin args.size => mkApp σ (mkNatLit i.val)
        Meta.mkLambdaFVars #[σ] (mkAppN (mkConst name) vals)
      addAndCompile (.defnDecl {
        name := n, type := mkConst ``Law, levelParams := [],
        value := mkApp (mkConst ``Law.compact) raw, hints := .regular 1, safety := .safe })
      addDecl (.thmDecl {
        name := n ++ `meaning, levelParams := [],
        type := mkApp (mkConst ``states) (mkConst n),
        value := mkApp2 (mkConst ``states_compact) raw proof })

open Hstar.Observation.Completion.Reflection.Work.Signed (Conservative)

def proof (l : List Law) (c : Law) : List QuotedTree := Id.run do
  let .eq a b := c.output | return []
  let enc := fun t => Reg.get (parameters c.forward.count) (lower t)
  let some steps := derive (hints l) (enc b) 128 (enc a) | return []
  return [Native.trace steps]

export_rule ident from Completion.identity_apply []
example : ident = Native.Examples.identity := rfl

open Hstar.Observation.Completion in
theorem separateAt (f g x : Completion) (h : ¬ app f x ≤ app g x) : ¬ f ≤ g :=
  fun i => h (app_mono i le_rfl)

export_rule separatePoint from separateAt []
example : separatePoint = Native.Examples.separate := rfl
theorem separate_safe : Conservative Head.rules [separatePoint.family] :=
  Native.Examples.separate_safe

export_rule monotone from Completion.app_mono []
export_rule composeOrder from Completion.comp_mono [Completion.comp]

theorem monotone_changes : ¬ Conservative Head.rules [monotone.family] :=
  Argument.changes

/-- Guess the context from the lower endpoint. A kernel equality check
against the entire clause guards all the slots, signs and other endpoint. -/
def guess (c : Law) : Hstar.Expr (Fin c.inputs.length) :=
  match c.output,c.inputs with
  | .le a _,_ :: _ => a.rename fun i => Fin.ofNat _ (i / 2)
  | _,_ => .const .s

theorem byContext (c : Law) (h : c = Argument.simultaneous (guess c)) :
    Conservative (base Argument.ordered) [c.family] :=
  h.symm ▸ Argument.conservative (guess c)

theorem monotone_safe : Conservative (base Argument.ordered) [monotone.family] :=
  byContext monotone rfl

theorem composeOrder_safe : Conservative (base Argument.ordered) [composeOrder.family] :=
  byContext composeOrder rfl

open Hstar.Observation.Completion in
theorem repeatOrder {x y : Completion} (h : x ≤ y) :
    (let a := app x x; app a a) ≤ (let b := app y y; app b b) := by
  have k := app_mono h h
  exact app_mono k k

export_rule repeated from repeatOrder []

theorem repeated_safe : Conservative (base Argument.ordered) [repeated.family] :=
  byContext repeated rfl

export_rule composition from Completion.comp_apply [Completion.comp]
export_rule exchange from Completion.tran_apply []
export_rule copy from Completion.copy_apply []
export_rule pairing from Completion.Horn.pair_at [Completion.pair]
export_rule first from Completion.Cut.OpenModel.hd_pair
  [Completion.Cut.OpenModel.hd, Completion.pair]
export_rule second from Completion.Cut.OpenModel.tl_pair
  [Completion.Cut.OpenModel.tl, Completion.pair]
export_rule distribute from Completion.Cut.OpenModel.push_at
  [Completion.Cut.OpenModel.push, Completion.comp, Completion.pair]

open Hstar.Observation.Completion in
theorem shared (f g x : Completion) :
    (let h := comp f g; app h x) = (let y := app g x; app f y) := by
  let a := app g x
  exact show app (comp f g) x = app f a from comp_apply f g x

export_rule viaLet from shared [Completion.comp]

example : composition = viaLet := rfl

def projections : List Law := [first,second,distribute]
def basis : List Law := [composition,exchange,copy,pairing,ident]

#eval show IO Unit from do
  let mut l := Native.head
  for (name,c) in [("composition",composition),("exchange",exchange),("copy",copy),
      ("pairing",pairing),("identity",ident),("first",first),("second",second),
      ("distribute",distribute)] do
    let [w] := proof l c | throw (IO.userError s!"missing proof for {name}")
    unless validate l c.plans [w] do throw (IO.userError s!"bad proof for {name}")
    let raw := match proof Native.head c with
      | [r] => s!"{Horn.number r} / {(Wire.bits r).length}"
      | _ => "not reached"
    IO.println s!"{name} {raw} -> {Horn.number w} / {(Wire.bits w).length}"
    l := l ++ [c]
  if validate Native.head exchange.plans (proof Native.head composition) then
    throw (IO.userError "wrong equation accepted")
  if validate Native.head first.plans (proof (Native.head ++ basis) first) then
    throw (IO.userError "accepted missing dependencies")

-- Kernel reduction checks the actual generated certificates.
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
theorem all_safe : Conservative Head.rules (base (basis ++ projections)) :=
  admit_series (prove := proof) (l := Native.head) (cs := basis ++ projections) (by decide +kernel)

theorem viaLet_safe : Conservative Head.rules [viaLet.family] :=
  admit_member all_safe (.head _)

#print axioms composition.meaning
#print axioms all_safe
#print axioms separate_safe
#print axioms composeOrder_safe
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
  let some steps := Export.derive [] (code x) 2 (code (.identity ▹ x)) |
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
