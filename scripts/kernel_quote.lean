import Hstar.Diffusion.LeafEdit
import Hstar.KernelRun.SubtypeCompiler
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

open Hstar.KernelRun.SubtypeCompiler (unary computes)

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

/-! ## The predicate can disappear from data but affect function equality -/

abbrev P (_ : Bool) := True
abbrev Q (_ : Bool) := True ∧ True
abbrev R (b : Bool) := b = true

def wide := Cases.bool.subtype P
def narrow := Cases.bool.subtype R

example : wide.restrict = (Cases.bool.subtype Q).restrict := rfl
example : wide.lit ⟨true,trivial⟩ = narrow.lit ⟨true,rfl⟩ := rfl
example : Reduces ((Cases.bool.subtype (fun _ => False)).restrict ▹ I ▹ K) .bottom :=
  Cases.bool.padded_apply (fun _ => False) I true

example : Apart I (K ▹ K) := by
  intro a b
  exact ⟨[K ▹ (K ▹ a),b,b],
    (((identity_apply _).app_left _).app_left _).trans (skip ..),
    .head (.app_left (.app_left (.k ..) _) _) (.single (.k ..))⟩

open Hstar.Observation.Completion.Reflection.Work

example : Proves Spine.rules (.eq (narrow.restrict ▹ I) (narrow.restrict ▹ (K ▹ K))) := by
  apply (narrow.restrict_proved (List.Subset.refl _) _ _).mpr
  rintro ⟨b,h⟩
  change b = true at h
  subst b
  exact Spine.reduce (List.Subset.refl _) (identity_apply K) |>.trans
    (.symm (Spine.reduce (List.Subset.refl _) (.single (.k ..))))

example : Proves Spine.rules (.nle wide.restrict narrow.restrict) := by
  apply (Cases.bool.subtype_negative P R (List.Subset.refl _) Spine.certified).mpr
  exact fun h => Bool.false_ne_true (h false trivial)

-- The family and equality proof are needed only for the replay certificate.
def move (p q : Bool → Prop) (h : p = q) (x : Subtype p) : Subtype q :=
  cast (congrArg Subtype h) x

def agrees (p : Bool → Prop) (x : Subtype p) (b : Bool) := x.val = b

theorem move_agrees (p q : Bool → Prop) (h : p = q) (x : Subtype p)
    (b : Bool) (ok : agrees p x b) : agrees q (move p q h x) b := by
  subst q
  exact ok

/-- An untrusted syntax pass proposes a bit and a proof of the projection.
A caller must check the proof against the original expression before use. -/
def propose : Lean.Expr → Option (Bool × Lean.Expr)
  | .app (.app (.app (.app (.const n _) a) p) b) x => do
    if n == ``Subtype.mk then
      let bit ← SubtypeCompiler.bit? b
      return (bit,mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b)
    if n == ``move then
      let (bit,cert) ← propose x
      return (bit,mkApp6 (mkConst ``move_agrees) a p b x (toExpr bit) cert)
    none
  | _ => none

def erase (env : Lean.Kernel.Environment) (p x : Lean.Expr) : Option Hstar.Term := do
  let (bit,cert) ← propose x
  let typ := mkApp3 (mkConst ``agrees) p x (toExpr bit)
  guard (SubtypeCompiler.checked env typ cert)
  return Cases.bool.lit bit

theorem pq : P = Q := funext fun _ => duplicateTrue

#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  let p := mkConst ``P
  let q := mkConst ``Q
  let r := mkConst ``R
  let mk := fun d (b : Bool) pr => mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Bool) d (toExpr b) pr
  let t := mkConst ``True.intro
  let both := mkApp4 (mkConst ``And.intro) (mkConst ``True) (mkConst ``True) t t
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true)
  for b in [false,true] do
    let x := mk p b t
    let y := mk q b both
    let z := mkApp4 (mkConst ``move) p q (mkConst ``pq) x
    let result := some (Cases.bool.lit b)
    unless erase env p x == result && erase env q y == result && erase env q z == result do
      throwError "erasure or explicit transport failed"
    if (erase env q x).isSome then throwError "accepted an untransported argument"
  unless erase env r (mk r true refl) == some K do throwError "lost singleton"
  if (erase env r (mk r false refl)).isSome then throwError "dropped an invalid proof"
  IO.println "subtypes share both Boolean literals, with transport and rejection checked"

/-! ## A literal function with a checked source equation -/

def projection (x : Subtype R) := x.val
def constant (_ : Subtype R) := true
def twice (x : Subtype R) := !(!x.val)
theorem absent : ¬ R false := Bool.false_ne_true
opaque symbolic : Bool := false
def stuck (x : Subtype R) := if x.val then true else symbolic

#eval show MetaM Unit from do
  let env := (← getEnv).toKernelEnv
  let r := mkConst ``R
  let f := mkConst ``projection
  let g := mkConst ``constant
  let t := mkConst ``twice
  let u := mkConst ``stuck
  let keep := fun _ : Bool => none
  let drop := fun b : Bool => if b then none else some (mkConst ``absent)
  let some a ← SubtypeCompiler.extract r f keep | throwError "projection"
  let some b ← SubtypeCompiler.extract r g keep | throwError "constant"
  let some c ← SubtypeCompiler.extract r t keep | throwError "double negation"
  unless a.term == I && b.term == K ▹ K && c.term == a.term do throwError "wrong literals"
  if (← SubtypeCompiler.compare env f g a b).isSome then throwError "premature merge"
  unless (← SubtypeCompiler.compare env f t a c).isSome do throwError "source replay failed"
  let some d ← SubtypeCompiler.extract r f drop | throwError "missing refutation"
  unless d.term == b.term && (← SubtypeCompiler.compare env f g d b).isSome do
    throwError "missing equality after refutation"
  if (← SubtypeCompiler.extract r f (fun _ => some (mkConst ``absent))).isSome then
    throwError "accepted refutation at wrong input"
  let header : Lean.ConstantVal := ⟨`Wire.fresh,[],mkConst ``True⟩
  let s := interface header [u]
  let some (.inl _) ← SubtypeCompiler.lower s r u keep | throwError "lost symbolic fallback"
  let some (.inr k) ← SubtypeCompiler.lower s r u drop | throwError "did not skip dead code"
  unless (← SubtypeCompiler.compare env u g k b).isSome do throwError "invalid dead branch proof"
  if (← SubtypeCompiler.lower s r (.bvar 0) keep).isSome then throwError "open input"
  IO.println "projection and constant merged after refutation, with equality replayed in Lean"

/-! ## When do the raw answers suffice? -/

open Hstar.KernelRun.Domain

-- Parity requires both answers, yet neither is invariant on its own.
def parity (p : Bool → Bool) := p true ^^ p false

example (x : Bool) : needed (fun p q => parity p = parity q) x ∧
    ¬ retained (fun p q => parity p = parity q) x := by
  constructor
  · refine ⟨fun y => decide (y = x),fun _ => false,fun y d => by simp [d],?_⟩
    cases x <;> decide
  exact fun h => Bool.false_ne_true (h.2 (fun _ => false) (fun _ => true) rfl)

open Hstar.Observation.Completion.DataTerms (value)
local notation "wrap" => SubtypeCompiler.Optional.wrap Cases.bool Bool.not
open GuardedEquality.Mask (key)

local notation "L" => JointSearch.laws
local notation "D" => Proves (Native.base L)

/-- The programs retain their ordinary short implementations. Only the
shared wrapper depends on the evidence for the optional false input. -/
theorem self (p n : Claim) (safe : D p → ¬ D n) :
    let z := key L p n
    let f := wrap z I
    let g := wrap z (K ▹ K)
    (D (.eq f g) ↔ D n) ∧ (value f = value g ↔ D n) ∧
    (D (.nle f g) ↔ D p) ∧ (D (.nle g f) ↔ D p) ∧
    (D (.eq (f ▹ (K ▹ I)) (K ▹ I)) ↔ D p) := by
  have i : Native.base L ⊆ Native.base L := List.Subset.refl _
  have j := JointSearch.certified
  have eq := SubtypeCompiler.Optional.equal Cases.bool Bool.not i j safe _
    (computes id) (computes (fun _ => true))
  have sep := SubtypeCompiler.Optional.signed Cases.bool Bool.not i j safe _
    (computes id) (computes (fun _ => true))
  have rev := SubtypeCompiler.Optional.signed Cases.bool Bool.not i j safe _
    (computes (fun _ => true)) (computes id)
  have act := SubtypeCompiler.Optional.calls Cases.bool Bool.not i j safe _ (computes id) false
  simp at eq sep rev act
  exact ⟨eq.1,eq.2,sep,rev,act⟩

/-- An explicit unresolved instance. Both source requests are impossible.
The two behaviors differ, but neither direction of separation is provable. -/
example :
    let missing := Claim.nle .bottom .bottom
    let z := key L missing missing
    let f := wrap z I
    let g := wrap z (K ▹ K)
    value f ≠ value g ∧ ¬ D (.eq f g) ∧ ¬ D (.nle f g) ∧ ¬ D (.nle g f) ∧
      ¬ D (.eq (f ▹ (K ▹ I)) (K ▹ I)) := by
  have no : ¬ D (.nle .bottom .bottom) := fun d => d.sound JointSearch.certified le_rfl
  obtain ⟨eq,sem,l,r,c⟩ := self (.nle .bottom .bottom) _ (fun _ => no)
  exact ⟨no ∘ sem.mp,no ∘ eq.mp,no ∘ l.mp,no ∘ r.mp,no ∘ c.mp⟩

-- Both calls share one condition. The true branch returns a function.
def family : Bool → Type
  | true => Bool → Bool
  | false => Bool

def outputs : ∀ x, Cases (family x)
  | true => endo
  | false => Cases.bool

def first : ∀ x, family x
  | true => id
  | false => true

def second : ∀ x, family x
  | true => fun _ => true
  | false => false

def table (f : ∀ x, family x) := Cases.bool.arrow (fun x => (outputs x).lit) f

example (p n : Claim) (safe : D p → ¬ D n) :
    let both := SubtypeCompiler.Optional.wrap Cases.bool (fun _ => true) (key L p n)
    (D (.eq (both (table first)) (both (table second))) ↔ D n) ∧
      (D (.nle (both (table first)) (both (table second))) ↔ D p) := by
  have ok (f : ∀ x, family x) : Cases.bool.Computes outputs f (table f) :=
    Cases.bool.apply _ f
  have i : Native.base L ⊆ Native.base L := List.Subset.refl _
  have j := JointSearch.certified
  have eq := SubtypeCompiler.Optional.equal Cases.bool (fun _ => true) i j safe outputs
    (ok first) (ok second)
  have neg := SubtypeCompiler.Optional.signed Cases.bool (fun _ => true) i j safe outputs
    (ok first) (ok second)
  have d : first false ≠ second false := Ne.symm Bool.false_ne_true
  exact ⟨eq.1.trans ⟨fun h => (h false d).2,fun k _ _ => ⟨rfl,k⟩⟩,
    neg.trans ⟨fun ⟨_,_,h⟩ => h rfl,fun k => ⟨false,d,fun _ => k⟩⟩⟩

-- A singleton can use TOP as its literal. Even a refuted call can
-- return the original literal, explaining the hypothesis on calls.
def singletonTop : Cases Unit where
  lit _ := .top
  tree := .app (.const K) (.var ())
  run v x := by cases x; exact .single (.k ..)
  apart h := (h (Subsingleton.elim ..)).elim

example :
    let p := Claim.nle .bottom .bottom
    let z := key L p (.eq I I)
    let u := K ▹ Hstar.Term.top
    Cases.bool.Computes (fun _ => singletonTop) (fun _ => ()) u ∧
      D (.eq (wrap z u ▹ (K ▹ I)) .top) ∧ ¬ D p := by
  have no : ¬ D (.nle .bottom .bottom) := fun h => h.sound JointSearch.certified le_rfl
  have i : Native.base L ⊆ Native.base L := List.Subset.refl _
  exact ⟨fun _ => .single (.k ..),SubtypeCompiler.Optional.excluded Cases.bool Bool.not i
    JointSearch.certified (fun h => (no h).elim) false rfl (.refl I) _,no⟩

end Example

/-! ## Optional spelling audit with `lake env lean --run scripts/kernel_quote.lean`

Count applications before rewriting. Intern child identifiers to share
identical syntax. Process quotation bottom up so the expanded copy is
never allocated. This does not simulate saturation or estimate runtime.
-/

namespace Footprint
open GuardedEquality

structure Graph where
  ids : Std.HashMap (Nat × Nat) Nat := {}
  apps : Array (Nat × Nat) := #[]

def record (a b : Nat) : StateM Graph Nat := do
  let g ← get
  if let some n := g.ids[(a,b)]? then return n
  let n := g.apps.size + 3
  set (Graph.mk (g.ids.insert (a,b) n) (g.apps.push (a,b)))
  return n

def intern : Hstar.Term → StateM Graph Nat
  | .s => pure 0
  | .k => pure 1
  | .j => pure 2
  | .app f x => do record (← intern f) (← intern x)

/-- Measure f applied to the quotation of its code. Entries for S, K
and J are respectively a leaf, a pair of leaves, and a leaf paired
with the code of K. An application adds two internal tree nodes. -/
def diagonalSize (f : Hstar.Term) : StateM Graph Nat := do
  let u ← intern f
  let body := (← get).apps
  let uses := fun i => u == i || body.any fun (a,b) => a == i || b == i
  let q ← if body.isEmpty && u == 0 then pure 0 else intern .quotedNode
  let pack := fun (x y : Nat) => do record (← record q x) y
  let k ← if uses 1 || uses 2 then pack 1 1 else pure 0
  let j ← if uses 2 then pack 1 k else pure 0
  let mut quoted := #[1,k,j]
  let mut counts := #[0,1,2]
  for (x,y) in body do
    quoted := quoted.push (← pack (← pack quoted[x]! quoted[y]!) 1)
    counts := counts.push (2 + counts[x]! + counts[y]!)
  let _ ← record u quoted[u]!
  return 1 + f.appCount + (Hstar.Term.quotedNode.appCount + 2) * counts[u]!

def measure (f : Hstar.Term) : Nat × Nat := (f.appCount,((intern f).run {}).2.apps.size)

def diagonalCount (f : Hstar.Term) : Nat × Nat :=
  let (n,g) := (diagonalSize f).run {}
  (n,g.apps.size)

def report : IO Unit := do
  for t in [Hstar.Term.s,Hstar.Term.k,Hstar.Term.j,Hstar.Term.identity,Hstar.Term.div] do
    unless diagonalCount t == measure (t.app (Hstar.Term.quoteTree (Transport.code t))) do
      throw (IO.userError "shared quotation disagrees with direct expansion")
  let m := Horn.checker (Native.compile JointSearch.laws)
  let f := (driver m [Mask.probe]).comp diagonal
  IO.println "expanded and distinct syntactic applications"
  IO.println s!"Boolean wrapper with S as placeholder {measure (SubtypeCompiler.Optional.restrict Cases.bool Bool.not .s)}"
  IO.println s!"checker {measure m.program}"
  IO.println s!"joint search {measure (JointSearch.engine m.loop)}"
  IO.println s!"before self-quotation {measure f}"
  IO.println s!"after self-quotation {diagonalCount f}"

end Footprint

def main : IO Unit := Footprint.report
