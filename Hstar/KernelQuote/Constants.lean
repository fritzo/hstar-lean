module

public import Hstar.KernelQuote.Expression

/-! # Translating closed Lean expressions to higher-order combinator programs -/

@[expose] public section
namespace Hstar.KernelQuote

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

def interface (g : Lean.ConstantVal) (terms : List Lean.Expr) : Signature :=
  ⟨(g.levelParams.map Input.universeParam ++
    (g.type :: terms).flatMap references).eraseDups,g.name,g.levelParams⟩

theorem binder_name (s : Signature) (n m : Lean.Name) (a b : Lean.Expr)
    (i j : Lean.BinderInfo) :
    s.quote (.lam n a b i) = s.quote (.lam m a b j) ∧
    s.quote (.forallE n a b i) = s.quote (.forallE m a b j) := ⟨rfl,rfl⟩

theorem no_loose (s : Signature) (i : Nat) : s.quote (.bvar i) = none := by
  simp [Signature.quote,translate]


end Hstar.KernelQuote
