module

public import Hstar.Oracle.WorkRealize
public import Hstar.Oracle.WorkComputation
import Hstar.Oracle.WorkDirectTransfer

/-! # The direct rules in every algebra passing the audited background test
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Realize
open Hstar.Algebra Flat
open Audit.Calculation (Endpoints Rearranges positive)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

def language (b : Bool) (a : Direct.Plan) : Bundle :=
  Direct.support ++ (Direct.list b).map (fun c => Direct.row (a c) c)

variable (m : Reading D) {lo hi : D}
variable (p : Endpoints D lo hi) (e : Audit.Calculation.Exchange D) (r : Rearranges D)
variable (l : ∀ x : D,
  Algebra.app (Algebra.app (Algebra.denote Audit.Short.blue) (Algebra.denote Term.identity)) x = x)

include p e r l
theorem background : Model m Direct.equations := by
  apply mixed
  apply Mixed.Algebraic.append _ (Mixed.Algebraic.six _ (positive p e r l))
  exact Mixed.Algebraic.computation _

theorem direct {b : Bool} {a : Direct.Plan} (k : Model m (language b a))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    m.unary .proof v(Annihilator.Literal.target Delta.alphabet q.encode) := by
  have t : Model m (Direct.fragment b a) := by
    rw [Direct.fragment,List.append_assoc]
    exact append m (background m p e r l) k
  exact replay m t (Direct.positiveSource (List.Subset.refl _) i)

end Realize

end Hstar.Observation.Completion.Reflection.Work
