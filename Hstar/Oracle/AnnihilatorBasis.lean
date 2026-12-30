module

public import Hstar.Oracle.PositiveBounds
public import Hstar.Oracle.AnnihilatorClauses
public import Hstar.Oracle.AnnihilatorTarget
import Hstar.Oracle.AnnihilatorGround

/-! # Annihilators over a program algebra with named bounds
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat.Annihilator
open Hstar.Algebra
open Loop.Ground (scott)
open Audit.Calculation (Endpoints Rearranges Exchange positive)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

theorem source_of_algebra {lo hi : D} (b : Endpoints D lo hi)
    (e : Audit.Calculation.Exchange D) (a : Rearranges D)
    (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (h : D → Prop) (t : Mixed.Algebraic.closed h (rules.map Mixed.plain))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    h v(Literal.target Delta.alphabet q.encode) :=
  Mixed.Algebraic.realize h (positive b e a l) t (source i)

end Flat.Annihilator

end Hstar.Observation.Completion.Reflection
