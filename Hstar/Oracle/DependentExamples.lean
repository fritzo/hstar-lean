module

public import Hstar.Oracle.DependentSyntax

/-! # Source derivations with no reference to an interpretation -/

@[expose] public section
namespace Hstar.DependentSyntax

def fiber := SortExpr.el .newest

/-- The identity at every observable type. -/
def poly := SortExpr.pi codes (.pi fiber (.el (.sub .newest .drop)))
def polyId := Expr.lam (.lam .newest)

theorem codeVar : Derives (typed [codes] codes .newest) :=
  .convert (.extend (.codes .empty)) (.use (.codes .empty)) (.subCodes (.drop (.codes .empty)))

theorem fiberType : Derives (.forms [codes] fiber) :=
  .el (.extend (.codes .empty)) codeVar

theorem polyType : Derives (.forms [] poly) :=
  .pi (.codes .empty) (.pi fiberType (.el (.extend fiberType)
    (.convert (.extend fiberType) (.subst codeVar (.drop fiberType)) (.subCodes (.drop fiberType)))))

theorem identity : Derives (typed [] poly polyId) :=
  .lam (.codes .empty) (.lam fiberType
    (.convert (.extend fiberType) (.use fiberType) (.subEl codeVar (.drop fiberType))))

def package := SortExpr.sigma codes fiber

theorem packageType : Derives (.forms [] package) := .sigma (.codes .empty) fiberType

theorem packaging : Derives (typed [] package (.pair .universeCode .universeCode)) := by
  have k := Derives.selfCode .empty
  have j := Derives.graph (.codes .empty) k
  have l := Derives.chain (.subEl codeVar j) (.codeEq (.select k))
  exact .pair fiberType k (.convert .empty k (.flip l))

theorem project {t : Expr} (i : Derives (typed [] package t)) :
    Derives (typed [] (.el (.sub .newest t.fst.graph)) t.snd) :=
  .convert .empty (.snd i) (.subEl codeVar (.graph (.codes .empty) (.fst i)))

theorem packedEta {t : Expr} (i : Derives (typed [] package t)) :
    Derives (.eq [] package t (.pair t.fst t.snd)) := .pairEta i

theorem reflexive (g : Telescope) (a : SortExpr) (i : Derives (.forms g a)) :
    Derives (.proves g (.all a (.equal (a.sub .drop) .newest .newest))) := by
  have v := Derives.use i
  have k := Derives.reindex i (.extend i) (.drop i)
  exact .generalize (.identity k v v) (.introEq k v v)

end Hstar.DependentSyntax
