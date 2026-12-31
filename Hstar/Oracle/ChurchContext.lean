module

public import Hstar.Oracle.ChurchHole

/-! # Natural operations with one distinguished input form a monoid -/

@[expose] public section
namespace Hstar.DependentSyntax.Church
namespace Folds
variable {n k : Nat} {sig : Signature n} {A B : Type}

abbrev Op (sig : Signature n) := Product (extend sig)

def tailAlg (a : Algebra (extend sig) A) : Algebra sig A := fun i => a i.succ

theorem unpack (a : Algebra (extend sig) A) : insert (a 0) (tailAlg a) = a := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Hom.restrict {a : Algebra (extend sig) A} {b : Algebra (extend sig) B} {g : A → B}
    (h : Hom a b g) : Hom (tailAlg a) (tailAlg b) g := fun i => h i.succ

def hole (sig : Signature n) : Op sig := fun _ a => a 0

def compose (z w : Op sig) : Op sig :=
  fun _ a => z _ (insert (w _ a) (tailAlg a))

theorem hole_natural (sig : Signature n) : Natural (hole sig) := fun _ _ _ _ _ h => h 0

variable {z w : Op sig}

theorem Natural.compose (i : Natural z) (j : Natural w) :
    Natural (compose z w) :=
  fun _ _ _ _ _ h => i _ _ _ _ _ (h.restrict.inserted (j _ _ _ _ _ h))

theorem left_unit (z : Op sig) : compose (hole sig) z = z := rfl

theorem right_unit (z : Op sig) : compose z (hole sig) = z := by
  funext A a
  exact congrArg (z A) (unpack a)

theorem assoc (z w v : Op sig) : compose (compose z w) v = compose z (compose w v) := rfl

theorem action (z w : Op sig) (t : Product sig) : fill (compose z w) t = fill z (fill w t) := rfl

end Folds
end Hstar.DependentSyntax.Church
