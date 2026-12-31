module

public import Hstar.Oracle.ChurchExtract
public import Hstar.Oracle.ChurchNative
public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.ChurchNaturality
import Hstar.Oracle.ChurchSpine
import Hstar.Oracle.ChurchTreeProgram
import Hstar.Oracle.ChurchTyping

/-! # Compiling Lean functions by evaluation at a free algebra -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n}
namespace Native
open Folds
variable {f g : Folds.Product sig}

def readTree (f : Folds.Product sig) := erase (tree f)

def program (f : Folds.Product sig) := treeTerm (readTree f)

theorem typed (f : Folds.Product sig) :
    Derives (DependentSyntax.typed [] (Church.typeOf sig) (quoteTree (readTree f))) :=
  quote_typed (fits (tree f))

theorem read_iff (i : Natural f) (j : Natural g) : readTree f = readTree g ↔ f = g :=
  ⟨fun h => (Folds.ext i j).mp (faithful h),congrArg readTree⟩

theorem recovered (f : Folds.Product sig) : Computation.extract (typed f) = readTree f :=
  Computation.extracted (typed f) (quoted _)

theorem negative (d : Spine.rules ⊆ s) (h : readTree f ≠ readTree g) :
    Proves s (.nle (program f) (program g)) := by
  apply Path.negative 0 0 (typed f) (typed g) d
  rwa [Computation.recover_eq,Computation.recover_eq,recovered,recovered]

theorem order_iff (i : Natural f) (j : Natural g) :
    DataTerms.value (program f) ≤ DataTerms.value (program g) ↔ f = g := by
  constructor
  · intro h
    apply (read_iff i j).mp
    exact Classical.byContradiction fun l =>
      (negative (List.Subset.refl _) l).sound Spine.certified h
  rintro rfl
  exact le_rfl

theorem prove (h : f = g) : Proves s (.eq (program f) (program g)) := by
  cases h
  exact .refl _

theorem equivalent (i : Natural f) (j : Natural g) (k : Certified s) :
    Proves s (.eq (program f) (program g)) ↔ f = g :=
  ⟨fun e => (order_iff i j).mp (le_of_eq (e.sound k)),prove⟩

theorem rejected (i : Natural f) (j : Natural g) (d : Spine.rules ⊆ s) (k : Certified s) :
    Proves s (.nle (program f) (program g)) ↔ f ≠ g :=
  ⟨fun e h => e.sound k ((order_iff i j).mpr h),
    fun h => negative d ((read_iff i j).not.mpr h)⟩

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
