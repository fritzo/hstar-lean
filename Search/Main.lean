module

public import Hstar.PairEnumeration
public import Search.HeadEval
public import Search.StressPairs
public import Hstar.ContinuationPairs

/-! Bounded evidence about the generated family, not a completeness decision. -/

@[expose] public section

open Hstar Hstar.Observation Hstar.Search

inductive PairExpr where
  | seed : Fin Term.pairSeeds.length → PairExpr
  | post : PairExpr → PairExpr
  | pre : PairExpr → PairExpr
  | comp : PairExpr → PairExpr → PairExpr
  deriving Repr

def codeComp (f g : Code) : Code := .app (.app .compose f) g

def PairExpr.codes : PairExpr → Code × Code
  | .seed i =>
      let p := Term.pairSeeds.get i
      (Code.ofTerm p.1, Code.ofTerm p.2)
  | .post p =>
      let (r, t) := p.codes
      (.app .compose r, .app .compose t)
  | .pre p =>
      let (r, t) := p.codes
      (.app (.ofTerm .cb) t, .app (.ofTerm .cb) r)
  | .comp p q =>
      let (r, t) := p.codes
      let (r', t') := q.codes
      (codeComp r r', codeComp t' t)

theorem codeComp_denote (f g : Code) :
    Behavior.ofCode (codeComp f g) = Algebra.comp (Behavior.ofCode f) (Behavior.ofCode g) := by
  change Behavior.app (Behavior.app (Behavior.ofCode .compose) (Behavior.ofCode f))
    (Behavior.ofCode g) = _
  rw [Behavior.primitive_b_eq]
  rfl

/-- Every expression enumerated by the executable belongs to the proved family. -/
theorem PairExpr.generated (p : PairExpr) :
    Behavior.GeneratedPair (Behavior.ofCode p.codes.1, Behavior.ofCode p.codes.2) := by
  induction p with
  | seed i =>
    change Behavior.GeneratedPair (Behavior.ofCode (.ofTerm (Term.pairSeeds.get i).1),
      Behavior.ofCode (.ofTerm (Term.pairSeeds.get i).2))
    rw [← Behavior.denote_eq, ← Behavior.denote_eq]
    apply Behavior.GeneratedPair.seed
    exact List.mem_map.mpr ⟨Term.pairSeeds.get i, List.get_mem _ _, rfl⟩
  | post p ih =>
    change Behavior.GeneratedPair
      (Behavior.app (Behavior.ofCode .compose) (Behavior.ofCode p.codes.1),
        Behavior.app (Behavior.ofCode .compose) (Behavior.ofCode p.codes.2))
    rw [Behavior.primitive_b_eq]
    exact .post ih
  | pre p ih =>
    change Behavior.GeneratedPair
      (Behavior.app (Behavior.ofCode (.ofTerm .cb)) (Behavior.ofCode p.codes.2),
        Behavior.app (Behavior.ofCode (.ofTerm .cb)) (Behavior.ofCode p.codes.1))
    rw [← Behavior.denote_eq]
    exact .pre ih
  | comp p q ih ih' =>
    change Behavior.GeneratedPair
      (Behavior.ofCode (codeComp p.codes.1 q.codes.1),
        Behavior.ofCode (codeComp q.codes.2 p.codes.2))
    rw [codeComp_denote, codeComp_denote]
    exact .comp ih ih'

def nextPairs (ps : Array PairExpr) : Array PairExpr := Id.run do
  let mut out := ps ++ (List.ofFn (fun i : Fin Term.pairSeeds.length => PairExpr.seed i)).toArray
  for p in ps do
    out := out.push (.post p)
    out := out.push (.pre p)
    for q in ps do
      out := out.push (.comp p q)
  return out

def passes (fuel : Nat) (callback : Term) (bottoms : Nat) (p : Code × Code) : Bool :=
  headSucceeds fuel (.app (.app (.ofTerm callback) p.1) p.2)
    (List.replicate bottoms .bot ++ List.replicate 4 .top)

/-- A small grammar of callbacks r (λi. s a (gate i s b) c (i d)). -/
def templateCallback (gate : Nat) (a b c d : Term) : Term :=
  let i : Expr (Option (Option (Option Empty))) := .var none
  let s : Expr (Option (Option (Option Empty))) := .var (some none)
  let supplied := match gate with
    | 0 => .const b
    | 1 => .app i (.const b)
    | 2 => .app (.app (.const .b) i) (.const b)
    | 3 => .app (.app (.const .b) (.const b)) i
    | 4 => .app i (.app s (.const b))
    | _ => .app (.app (.const .b) i) (.app s (.const b))
  let inner := .app (.app (.app (.app s (.const a)) supplied) (.const c)) (.app i (.const d))
  Expr.close (Expr.abstract (Expr.abstract (.app (.var (some none)) (Expr.abstract inner))))

def scanTemplates (ps : Array PairExpr) (fuel limit : Nat) (guarded : Bool := false) : IO Unit := do
  let generated := ps.map (fun p => (p, p.codes))
  let mut witnesses := generated.extract 0 Term.pairSeeds.length
  let falseTerm := Term.app .k .identity
  let basis := #[("K", Term.k), ("KI", falseTerm), ("K|KI", Term.join .k falseTerm),
    ("diagonal", Term.app .w .identity), ("lower", Term.lower), ("I", Term.identity),
    ("push", Term.push), ("BOT", Term.bottom), ("TOP", Term.top)]
  let stress := #[(Code.ofTerm atIdentity, Code.ofTerm (.app .c .identity)),
    (Code.ofTerm atK, Code.ofTerm inject), (Code.ofTerm diagonal, Code.k)]
  let stress := if guarded then stress ++
    #[(Code.ofTerm atIdentity, Code.ofTerm Term.semiContinuation),
      (Code.ofTerm atIdentity, Code.ofTerm Term.wideSemiContinuation)] else stress
  if guarded then
    let calibration := Expr.close (Expr.abstract (Expr.abstract
      (.app (.app (.var none) (.const .bottom)) (.const .k))))
    for p in stress.extract 3 stress.size do
      if !(passes fuel calibration 0 p) then
        IO.println "Guarded calibration missed the proved s BOT K = TOP; increase fuel."
    (← IO.getStdout).flush
  let mut tested := 0
  let mut positives := 0
  let mut guardedExtra := 0
  let mut gaps := 0
  let total := 6 * basis.size ^ 4 * 3
  -- A fixed permutation spreads bounded runs across every template parameter.
  for index in [:min limit total] do
    let mut code := (index * 31933) % total
    let bottoms := code % 3
    code := code / 3
    let gate := code % 6
    code := code / 6
    let (an, a) := (basis[code % basis.size]?).getD ("I", .identity)
    code := code / basis.size
    let (bn, b) := (basis[code % basis.size]?).getD ("I", .identity)
    code := code / basis.size
    let (cn, c) := (basis[code % basis.size]?).getD ("I", .identity)
    code := code / basis.size
    let (dn, d) := (basis[code % basis.size]?).getD ("I", .identity)
    let callback := templateCallback gate a b c d
    tested := tested + 1
    let baseline := (stress.extract 0 3).any (passes fuel callback bottoms)
    let positive := baseline || (guarded && (stress.extract 3 stress.size).any (passes fuel callback bottoms))
    if positive then
      positives := positives + 1
      if !baseline then guardedExtra := guardedExtra + 1
      if !(witnesses.any (fun p => passes fuel callback bottoms p.2)) then
        match generated.find? (fun p => passes fuel callback bottoms p.2) with
        | some p =>
          witnesses := witnesses.push p
          IO.println s!"New cover witness: gate={gate}, a={an}, b={bn}, c={cn}, d={dn}, BOTs={bottoms}"
          IO.println s!"{reprStr p.1}"
        | none =>
          gaps := gaps + 1
          IO.println s!"UNCOVERED WITHIN BOUNDS: gate={gate}, a={an}, b={bn}, c={cn}, d={dn}, BOTs={bottoms}"
          IO.println "A positive stress observation was proved; bounded absence is not a refutation."
    if tested % (if guarded then 100 else 1000) == 0 || gaps ≥ 10 then
      IO.println s!"Scanned={tested}, positive={positives}, cover size={witnesses.size}, bounded gaps={gaps}"
      (← IO.getStdout).flush
    if gaps ≥ 10 then return
  IO.println s!"Final: scanned={tested}, positive={positives}, cover size={witnesses.size}, bounded gaps={gaps}"
  if guarded then IO.println s!"Additional positive templates from guarded targets: {guardedExtra}"

def main (args : List String) : IO Unit := do
  let depth := ((args[0]?).bind String.toNat?).getD 2
  let fuel := ((args[1]?).bind String.toNat?).getD 3000
  IO.println s!"Bounded positive search: depth={depth}, head fuel={fuel}, TOP suffix=4."
  (← IO.getStdout).flush
  let probes := ((List.range 5).map (fun n => (s!"advisor+{n}BOT", stressCallback, n))) ++
    ((List.range 5).map (fun n => (s!"gated+{n}BOT", gatedCallback, n))) ++
    [("roundtrip", roundtripCallback, 0)]
  let stressPairs := [("type raising", (.ofTerm atIdentity, .ofTerm (.app .c .identity)), true),
    ("projection/injection", (.ofTerm atK, .ofTerm inject), true),
    ("diagonal/K", (.ofTerm diagonal, Code.k), false)]
  for (name, p, calibration) in stressPairs do
    for (probeName, callback, bottoms) in probes do
      let success := passes fuel callback bottoms p
      IO.println s!"{name}, {probeName}: success={success}"
      if calibration && !success then IO.println "Calibration missed a known success; increase fuel."
  let mut ps := #[]
  for _ in [:depth] do
    ps := nextPairs ps
  IO.println s!"Generated expressions (with duplicates): {ps.size}"
  if args[2]? == some "scan" || args[2]? == some "guarded-scan" then
    let limit := ((args[3]?).bind String.toNat?).getD 5000
    scanTemplates ps fuel limit (args[2]? == some "guarded-scan")
    return
  for (probeName, callback, bottoms) in probes do
    let mut count := 0
    let mut first : Option PairExpr := none
    for p in ps do
      if passes fuel callback bottoms p.codes then
        count := count + 1
        if first.isNone then first := some p
    IO.println s!"{probeName}: {count} bounded successes"
    if let some p := first then IO.println s!"first witness: {reprStr p}"
  IO.println "No bounded witness is not a proof of nonconvergence or incompleteness."
