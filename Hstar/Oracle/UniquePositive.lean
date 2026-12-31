module

public import Hstar.Oracle.UniqueCompiler
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.UniqueRetraction

/-! # Eliminating all positive fixed point rules including signed orientations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "V" => Term.closure
local notation "D" => Term.div
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP
namespace FixedType
open Work.Fixed
local notation "U" => Work.Fixed.native.test
local notation "N" => Work.Fixed.native.reject
local notation "L" => Saturate.l
local notation "R" => Saturate.r

theorem introRules (r : Base b s) : Conservative s Work.Fixed.native.introRules := by
  apply compile r
  · intro c k σ
    simp only [Port.introRules,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [one,two,supports,Named.Fragment,Named.Supports,Work.Fixed.native]
  intro A _ u _ m h i z c k σ
  simp only [Port.introRules,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Named.Sound,one,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,
      yes m,eq,le m,m.comp,m.invoke Y]
  · exact fun _ => UniquePoint.of_constant h (t := σ 0)
      (fun x => (m.point _ x).trans (m.const _ _))
  · exact UniquePoint.rotate h
  · exact fun p => p.compose h i rfl
  · exact UniquePoint.root h
  · exact fun p => p.1.compose h i p.2
  exact fun p => p.2.1.shrink h i p.1 p.2.2

theorem elimination (r : Base b s) : Conservative s Work.Fixed.native.elimination := by
  apply compile r
  · intro c k σ
    simp only [Port.elimination,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [one,two,supports,Named.Fragment,Named.Supports,Work.Fixed.native,Work.strict]
  intro A _ u _ m h i z c k σ
  simp only [Port.elimination,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Named.Sound,one,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      yes m,eq,le m,strict m,m.comp,m.invoke Y,m.ap]
  · exact fun p => p.1.upper h p.2
  · exact fun p => p.1 _ p.2
  · exact fun p => p.1.commute h p.2
  · exact fun p => p.1.coincide h p.2.1 p.2.2
  · exact fun p => StrictDetector.strict m h z p.1 p.2
  exact fun p => p.1.expansive h m p.2

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
