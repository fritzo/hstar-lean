module

public import Hstar.Oracle.ChurchNative

/-! # Substitution for a distinguished nullary constructor -/

@[expose] public section
namespace Hstar.DependentSyntax.Church
namespace Folds
variable {n k : Nat} {sig : Signature n} {A B : Type}

def extend (sig : Signature n) : Signature (n+1) := Fin.cases 0 sig

def insert (x : A) (a : Algebra sig A) : Algebra (extend sig) A :=
  Fin.cases (motive := fun i => Arrows A (extend sig i)) x a

theorem head (x : A) (a : Algebra sig A) : insert x a 0 = x := rfl

theorem tail (x : A) (a : Algebra sig A) (i : Fin n) : insert x a i.succ = a i := rfl

theorem Hom.inserted {a : Algebra sig A} {b : Algebra sig B} {g : A → B}
    (h : Hom a b g) {x : A} {y : B} (e : g x = y) :
    Hom (insert x a) (insert y b) g := by
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact h j

def fill (f : Product (extend sig)) (g : Product sig) : Product sig :=
  fun A a => f A (insert (g A a) a)

theorem Natural.fill {f : Product (extend sig)} {g : Product sig}
    (i : Natural f) (j : Natural g) : Natural (fill f g) :=
  fun A B a b h l => i _ _ _ _ h (l.inserted (j A B a b h l))

end Folds
end Hstar.DependentSyntax.Church
