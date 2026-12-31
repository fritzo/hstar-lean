module

public import Hstar.Oracle.ChurchSignature

/-! # Natural polymorphic functions in Lean over arbitrary finite signatures -/

@[expose] public section
namespace Hstar.DependentSyntax.Church
namespace Folds
variable {n k : Nat} {sig : Signature n} {A B : Type}

/-- Trees indexed by the number of children still required. -/
inductive Part (sig : Signature n) : Nat → Type
  | symbol (i : Fin n) : Part sig (sig i)
  | app {k : Nat} : Part sig (k+1) → Part sig 0 → Part sig k

abbrev Data (sig : Signature n) := Part sig 0

def erase : {k : Nat} → Part sig k → Tree n
  | _, .symbol i => .symbol i
  | _, .app f x => .app (erase f) (erase x)

theorem fits (t : Part sig k) : Fits sig k (erase t) := by
  induction t with
  | symbol i => exact .symbol i
  | app _ _ ih jh => exact .app ih jh

theorem heq {l : Nat} {t : Part sig k} {u : Part sig l} (h : erase t = erase u) :
    HEq t u := by
  induction t generalizing l with
  | symbol i =>
    cases u with
    | symbol j => cases Tree.symbol.inj h; rfl
    | app => cases h
  | app f x ih jh =>
    cases u with
    | symbol => cases h
    | app g y =>
      have e := Tree.app.inj h
      have w := ih e.1
      have d := jh e.2
      have q := Fits.unique (fits f) (e.1.symm ▸ fits g)
      cases Nat.succ.inj q
      rw [eq_of_heq w,eq_of_heq d]

theorem faithful {t u : Part sig k} (h : erase t = erase u) : t = u :=
  eq_of_heq (heq h)

def Arrows (A : Type) : Nat → Type
  | 0 => A
  | i+1 => A → Arrows A i

def Algebra (sig : Signature n) (A : Type) := ∀ i, Arrows A (sig i)
def Product (sig : Signature n) := (A : Type) → Algebra sig A → A

def fold (a : Algebra sig A) : {k : Nat} → Part sig k → Arrows A k
  | _, .symbol i => a i
  | _, .app f x => (show A → _ from fold a f) (fold a x)

def roll : {k : Nat} → Part sig k → Arrows (Data sig) k
  | 0, t => t
  | k+1, t => fun x => roll (Part.app t x)
termination_by k _ => k

def initial (sig : Signature n) : Algebra sig (Data sig) := fun i => roll (.symbol i)

def tree (f : Product sig) := f (Data sig) (initial sig)

def denote (t : Data sig) : Product sig := fun _ a => fold a t

def Preserves (g : A → B) : (k : Nat) → Arrows A k → Arrows B k → Prop
  | 0, x, y => g x = y
  | k+1, f, h => ∀ x : A, Preserves g k (f x) (h (g x))

def Hom (a : Algebra sig A) (b : Algebra sig B) (g : A → B) :=
  ∀ i, Preserves g (sig i) (a i) (b i)

def Natural (f : Product sig) :=
  ∀ (A B : Type) (a : Algebra sig A) (b : Algebra sig B) (g : A → B),
    Hom a b g → g (f A a) = f B b

end Folds
end Hstar.DependentSyntax.Church
