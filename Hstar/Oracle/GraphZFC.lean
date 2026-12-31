module

public import Hstar.Oracle.GraphHorn
import Hstar.Oracle.GraphRepresentation
import Hstar.Oracle.GraphReduction
public import Hstar.Oracle.WorkRows
import Hstar.Oracle.ClassModel

/-! # Direct transfer of set theory by a callback membership graph

The one extra fact asserts existence of a model. The soundness
argument supplies a well-founded example, while quantification in
the conclusion includes all models.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Hstar.Membership.Classes
open Work (Certified Proves)

namespace Presentation
variable {t : List Sentence} (h : Work.Graph.Presentation t)
include h

theorem certified (b : Bool) : Certified (theory b t) := by
  obtain ⟨r,_,_,k⟩ := Domain.elementary.{0}
  exact certified_models.mpr ⟨_,(encode_iff (DataPrograms.iterates Shallow.Splits.identity)
    r 0 t).mpr (fun q i => (k q).mpr (h.actual q i))⟩

theorem transfer (b : Bool) (p : Sentence) :
    let goal := Proves (theory b t) (assertion t p.restrict)
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  refine ⟨fun d => (Direct.exact (certified h b) (core_in b t) (fact_in b t)).mpr
    (h.proof d),fun a => (restriction p Domain.mem.{0}).mp ?_⟩
  obtain ⟨r,_,_,k⟩ := Domain.elementary.{0}
  let A := DataPrograms.iterates Shallow.Splits.identity
  have m := (encode_iff A r 0 t).mpr (fun q i => (k q).mpr (h.actual q i))
  exact (k _).mp (((represents A r 0).closed _).mp
    ((assertion_true.mp (a.sound (certified h b))).2 _ m))

theorem collapse (b : Bool) {p : Sentence} (i : ZFC.Derivation p)
    (j : ZFC.Derivation (.neg p)) (x y : Term) : Proves (theory b t) (.eq x y) := by
  obtain ⟨a⟩ := h.proof i
  obtain ⟨d⟩ := h.proof j
  exact Direct.collapse (core_in b t) (fact_in b t) a d x y

end Presentation

theorem row_transfer (b : Bool) (p : Sentence) :
    let goal := Proves (theory b Rows.theory) (assertion Rows.theory p.restrict)
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) :=
  Presentation.transfer Work.Graph.rows b p

end Hstar.Observation.Completion.Reflection.Direct
