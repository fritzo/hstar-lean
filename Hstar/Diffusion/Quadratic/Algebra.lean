module


/-!
# Algebras with generators and binary operations
-/

@[expose] public section

namespace Hstar.Diffusion.Quadratic

/-- A signature consists of generator labels A and binary operation labels B. -/
structure Algebra (A B X : Type) where
  gen : A → X
  op : B → X → X → X

variable {A B X Y : Type}

/-- A map respecting the labelled operations, including the generators. -/
structure Hom (M : Algebra A B X) (N : Algebra A B Y) where
  toFun : X → Y
  gen : ∀ a, toFun (M.gen a) = N.gen a
  op : ∀ b x y, toFun (M.op b x y) = N.op b (toFun x) (toFun y)

/-- A quotient presentation consists of a homomorphism onto the target. -/
def Hom.IsQuotient {M : Algebra A B X} {N : Algebra A B Y} (q : Hom M N) : Prop :=
  Function.Surjective q.toFun

end Hstar.Diffusion.Quadratic
