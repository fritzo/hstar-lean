module

public import Hstar.KernelQuote.Codec
public import Hstar.OptimizedAbstraction

/-! # Closed Lean expressions as nameless higher-order programs -/

@[expose] public section
namespace Hstar.KernelQuote

/-! ## Nameless programs with reversible optimized abstraction -/

section
/-- A program retains the boundaries of shared combinator abbreviations. -/
abbrev Program := Expr Empty

/-- Inspect a compiler-produced function at a fresh formal argument. -/
def openBody {α : Type} : Expr α → Option (Expr (Option α))
  | .const i => if i = Term.identity then some (.var none) else none
  | .app (.const op) x => if op = .k then some (x.rename some) else none
  | .app (.app (.const op) x) y => do
      if op = .s then return .app (← openBody x) (← openBody y)
      if op = .b then return .app (x.rename some) (← openBody y)
      if op = .c then return .app (← openBody x) (y.rename some)
      none
  | _ => none

variable {α : Type}

theorem weaken_lower {e : Expr (Option α)} {r : Expr α} (h : e.lower = some r) :
    r.rename some = e := by
  induction e generalizing r with
  | var x => cases x <;> simp [Expr.lower] at h; subst r; rfl
  | const t => simp [Expr.lower] at h; subst r; rfl
  | app f x i j =>
    rw [Expr.lower] at h
    obtain ⟨u,a,d⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,b,e⟩ := Option.bind_eq_some_iff.mp d
    cases Option.some.inj e
    rw [Expr.rename,i a,j b]

theorem open_abstract (e : Expr (Option α)) :
    openBody e.abstractOptimized = some e := by
  induction e with
  | var x => cases x <;> rfl
  | const => rfl
  | app f x i j =>
    cases a : f.lower <;> cases b : x.lower <;>
      simp only [Expr.abstractOptimized,a,b,openBody,Expr.rename,
        show Term.b ≠ .s by decide,show Term.c ≠ .s by decide,
        show Term.c ≠ .b by decide,↓reduceIte,i,j,pure]
    all_goals first | rfl | rw [weaken_lower a,weaken_lower b] | rw [weaken_lower a] | rw [weaken_lower b]
    all_goals rfl

/-- The body really is a program function, also at arguments outside the image. -/
theorem beta {D : Type} [CombinatoryAlgebra D] (e : Expr (Option α)) (ρ : α → D) (x : D) :
    Algebra.app (Algebra.eval ρ e.abstractOptimized) x = Algebra.eval (Algebra.extend ρ x) e :=
  Algebra.abstractOptimized_apply e ρ x

/-- Only the host linker sees these keys. Every reference in a program is bound. -/
inductive Input where
  | constant (declaration : Lean.Name)
  | universeParam (parameter : Lean.Name)
  | projection (inductiveType : Lean.Name) (field : Nat)
  deriving DecidableEq, Repr

/-- Close a dependency by the same operation as a local binder. -/
def bindInput (p : Input) (t : Expr Input) : Expr Input :=
  (t.rename (fun a => if a = p then none else some a)).abstractOptimized

def supply (p : Input) (t : Expr Input) : Option (Expr Input) :=
  (openBody t).map (Expr.rename (fun a => a.getD p))

theorem supply_bind (p : Input) (t : Expr Input) : supply p (bindInput p t) = some t := by
  rw [supply,bindInput,open_abstract,Option.map_some]
  apply congrArg some
  induction t with
  | var a => by_cases h : a = p <;> simp [Expr.rename,h]
  | const => rfl
  | app f x i j => simp only [Expr.rename,i,j]

def link (ps : List Input) (t : Expr Input) : Option Program :=
  let rec closed : Expr Input → Option Program
    | .var _ => none
    | .const c => some (.const c)
    | .app f a => do return .app (← closed f) (← closed a)
  closed (ps.foldr bindInput t)

def unlink (ps : List Input) (t : Program) : Option (Expr Input) :=
  ps.foldlM (fun a p => supply p a) (t.rename Empty.elim)

theorem linked {u : Expr Input} {p : Program} (h : link.closed u = some p) :
    p.rename (Empty.elim : Empty → Input) = u := by
  induction u generalizing p with
  | var => contradiction
  | const => cases Option.some.inj h; rfl
  | app f a i j =>
    rw [link.closed] at h
    obtain ⟨b,d,e⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,k,v⟩ := Option.bind_eq_some_iff.mp e
    cases Option.some.inj v
    rw [Expr.rename,i d,j k]

theorem unlink_link {ps : List Input} {u : Expr Input} {p : Program} (h : link ps u = some p) :
    unlink ps p = some u := by
  rw [unlink,linked h]
  clear h
  induction ps with
  | nil => rfl
  | cons a ps i => simp [supply_bind,i]

def pair (x y : Expr α) : Expr α := .app (.app (.const .quotedNode) x) y

def data (x : QuotedTree) : Expr α := .const (.quoteTree x)

def tag (i : Nat) (x : Expr α) : Expr α := pair (data (TreeCode.nat i)) x

def unpair : Expr α → Option (Expr α × Expr α)
  | .app (.app (.const n) x) y => if n = Term.quotedNode then some (x,y) else none
  | _ => none

def undata : Expr α → Option QuotedTree
  | .const x => Codec.unquoteTree x
  | _ => none

def untag (x : Expr α) : Option (Nat × Expr α) := do
  let (n,v) ← unpair x
  return (← TreeCode.getNat (← undata n),v)

theorem pair_back (x y : Expr α) : unpair (pair x y) = some (x,y) := by
  simp [unpair,pair]

theorem data_back (x : QuotedTree) : undata (data (α := α) x) = some x :=
  (Codec.unquoteTree_iff ..).mpr rfl

theorem tag_back (i : Nat) (x : Expr α) : untag (tag i x) = some (i,x) := by
  simp [untag,tag,pair_back,data_back,TreeCode.getNat_nat]

/- The wire carries combinator applications. It has no case for a variable. -/
namespace Transport

def basis : List Term := [.k,.c,.s,.identity,.quotedNode,.j]

/-- A quoted tree already carries its data. Store it once, without expanding its constructor. -/
def atom (t : Term) : QuotedTree :=
  if t ∈ basis then .node .leaf (digits (basis.idxOf t))
  else match Codec.unquoteTree t with
    | some x => .node (.node .leaf .leaf) x
    | none => .node (.node .leaf (.node .leaf .leaf)) (code t)

def readAtom : QuotedTree → Option Term
  | .node .leaf i => do return ← basis[← number i]?
  | .node (.node .leaf .leaf) x => some (.quoteTree x)
  | .node (.node .leaf (.node .leaf .leaf)) x => some (readTerm (fun _ => .s) x)
  | _ => none

theorem read_atom (t : Term) : readAtom (atom t) = some t := by
  unfold atom
  split
  next h =>
    simp [readAtom,number_digits,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h),List.getElem_idxOf]
  split
  next x h => exact congrArg some ((Codec.unquoteTree_iff t x).mp h)
  exact congrArg some (read_code _ t)

def put : Program → QuotedTree
  | .var x => nomatch x
  | .const t => if t = .b then .leaf else .node .leaf (atom t)
  | .app f x => applyCode (put f) (put x)

def read : QuotedTree → Option Program
  | .leaf => some (.const .b)
  | .node .leaf t => Expr.const <$> readAtom t
  | .node (.node f x) .leaf => do return .app (← read f) (← read x)
  | _ => none

theorem roundtrip (p : Program) : read (put p) = some p := by
  induction p with
  | var x => nomatch x
  | const t => by_cases h : t = .b <;> simp [put,h,read,read_atom]
  | app f x i j => simp [put,read,applyCode,i,j]

end Transport

def program : Codec Program := ⟨Transport.put,Transport.read,Transport.roundtrip⟩
end

/-! ## Translating closed Lean expressions to higher-order combinator programs -/

variable {α : Type}

/-- The stack is local to the Lean reader. No position is written into a program. -/
structure Scope (α : Type) where
  global : Input → α
  locals : List α

def Scope.enter {β : Type} (s : Scope α) (lift : α → β) (x : β) : Scope β :=
  ⟨lift ∘ s.global, x :: s.locals.map lift⟩

/-- Higher-order abstract syntax. Only the compiler chooses how to represent a variable. -/
def bind (body : ∀ {β : Type}, (α → β) → β → Option (Expr β)) : Option (Expr α) :=
  Expr.abstractOptimized <$> body some none

def level (s : Scope α) : Lean.Level → Option (Expr α)
  | .zero => some (data .leaf)
  | .succ x => do return tag 0 (← level s x)
  | .max a b => do return tag 1 (pair (← level s a) (← level s b))
  | .imax a b => do return tag 2 (pair (← level s a) (← level s b))
  | .param n => some (.var (s.global (.universeParam n)))
  | .mvar _ => none

def levels (s : Scope α) : List Lean.Level → Option (Expr α)
  | [] => some (data .leaf)
  | x :: xs => do return pair (← level s x) (← levels s xs)

def literal : Codec Lean.Literal where
  put
    | .natVal i => .node .leaf (natural.put i)
    | .strVal t => .node (.node .leaf .leaf) (text.put t)
  read
    | .node .leaf a => Lean.Literal.natVal <$> natural.read a
    | .node (.node .leaf .leaf) a => Lean.Literal.strVal <$> text.read a
    | _ => none
  back x := by cases x <;> simp [Codec.back]

/-- In a binder the final field is the actual function of the new variable. -/
def translate {β : Type} (s : Scope β) : Lean.Expr → Option (Expr β)
  | .bvar i => .var <$> s.locals[i]?
  | .fvar _ | .mvar _ => none
  | .sort u => do return tag 0 (← level s u)
  | .const n us => do return tag 1 (pair (.var (s.global (.constant n))) (← levels s us))
  | .app f x => do return tag 2 (pair (← translate s f) (← translate s x))
  | .lam _ a b _ => do
    return tag 3 (pair (← translate s a) (← bind fun lift x => translate (s.enter lift x) b))
  | .forallE _ a b _ => do
    return tag 4 (pair (← translate s a) (← bind fun lift x => translate (s.enter lift x) b))
  | .letE _ a x b flag => do
    return tag 5 (pair (← translate s a)
      (pair (← translate s x) (pair (data (boolean.put flag))
        (← bind fun lift y => translate (s.enter lift y) b))))
  | .lit l => some (tag 6 (data (literal.put l)))
  | .mdata _ e => translate s e
  | .proj n i x => do
    return tag 7 (pair (.var (s.global (.projection n i))) (← translate s x))

/-- A fixed, trusted interface shared between statements and proofs. -/
structure Signature where
  inputs : List Input
  name : Lean.Name
  universes : List Lean.Name

def Signature.quote (s : Signature) (e : Lean.Expr) : Option Program :=
  (translate ⟨id,[]⟩ e).bind (link s.inputs)

/-- Collect dependencies at the host, excluding all local binder names. -/
def references : Lean.Expr → List Input
  | .const n _ => [.constant n]
  | .proj n i x => .projection n i :: references x
  | .app a b | .lam _ a b _ | .forallE _ a b _ => references a ++ references b
  | .letE _ a x b _ => references a ++ references x ++ references b
  | .mdata _ x => references x
  | _ => []

/-- Later discoveries are bound on the outside. This lets each old program
grow by one constant wrapper per new dependency. -/
def interface (g : Lean.ConstantVal) (terms : List Lean.Expr) : Signature :=
  ⟨(g.levelParams.map Input.universeParam ++
    (g.type :: terms).flatMap references).eraseDups.reverse,g.name,g.levelParams⟩

theorem binder_name (s : Signature) (n m : Lean.Name) (a b : Lean.Expr)
    (i j : Lean.BinderInfo) :
    s.quote (.lam n a b i) = s.quote (.lam m a b j) ∧
    s.quote (.forallE n a b i) = s.quote (.forallE m a b j) := ⟨rfl,rfl⟩

theorem no_loose (s : Signature) (i : Nat) : s.quote (.bvar i) = none := by
  simp [Signature.quote,translate]

/-! ## Extending a shared interface -/

private theorem close_rename (p : Program) :
    link.closed (p.rename Empty.elim) = some p := by
  induction p with
  | var i => nomatch i
  | const t => rfl
  | app f x i j => simp [Expr.rename,link.closed,i,j]

private theorem lower_closed (p : Program) (i : Input) :
    ((p.rename Empty.elim).rename (fun a => if a = i then none else some a)).lower =
      some (p.rename Empty.elim) := by
  induction p with
  | var j => nomatch j
  | const => rfl
  | app f x j k => simp [Expr.rename,Expr.lower,j,k]

/-- One application of the constant combinator lifts any old program. -/
def weakenProgram (p : Program) : Program := .app (.const .k) p

private theorem bind_closed (p : Program) (i : Input) :
    bindInput i (p.rename Empty.elim) = (weakenProgram p).rename Empty.elim := by
  cases p with
  | var j => nomatch j
  | const => rfl
  | app f x => simp only [bindInput,Expr.rename,Expr.abstractOptimized,lower_closed,weakenProgram]

theorem supply_closed (p : Program) (i : Input) :
    supply i ((weakenProgram p).rename Empty.elim) = some (p.rename Empty.elim) := by
  rw [← bind_closed,supply_bind]

private theorem link_cons (p : Program) (i : Input) (ps : List Input) (e : Expr Input) :
    link (i :: ps) e = some (weakenProgram p) ↔ link ps e = some p := by
  constructor
  · intro h
    have v := linked h
    rw [List.foldr_cons] at v
    have d := supply_closed p i
    rw [v,supply_bind] at d
    rw [link,Option.some.inj d,close_rename]
  intro h
  rw [link,List.foldr_cons,← linked h,bind_closed,close_rename]

def Signature.prepend (s : Signature) (i : Input) : Signature := {s with inputs := i :: s.inputs}

theorem quote_cons (s : Signature) (i : Input) (e : Lean.Expr) (p : Program) :
    (s.prepend i).quote e = some (weakenProgram p) ↔ s.quote e = some p := by
  simp only [Signature.prepend,Signature.quote,Option.bind_eq_some_iff,link_cons]

/-- Dependencies discovered later are added outside all existing arguments. -/
theorem interface_append (g : Lean.ConstantVal) (xs ys : List Lean.Expr) :
    ∃ extra : List Input, interface g (xs ++ ys) =
      extra.foldr (fun i s => s.prepend i) (interface g xs) := by
  have h (extra : List Input) (s : Signature) :
      extra.foldr (fun i q => q.prepend i) s = {s with inputs := extra ++ s.inputs} := by
    induction extra with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons,ih]; rfl
  unfold interface
  simp only [← List.cons_append,List.flatMap_append,← List.append_assoc]
  rw [List.eraseDups_append,List.reverse_append]
  simp only [h]
  exact ⟨_,rfl⟩

end Hstar.KernelQuote
