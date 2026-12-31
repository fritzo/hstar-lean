module

public import Hstar.Oracle.UniqueCompiler
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.UniqueRetraction

/-! # Eliminating negative uniqueness and closure rules -/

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

theorem comparison (r : Base b s) : Conservative s Work.Fixed.native.comparison := by
  apply compile r
  · intro c k σ
    simp only [Port.comparison,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [one,two,supports,Named.Fragment,Named.Supports,Work.Fixed.native,Work.strict]
  intro A _ u _ m h i z c k σ
  simp only [Port.comparison,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Named.Sound,one,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      yes m,no m,le m,nle m,strict m,m.comp,m.invoke Y,m.ap]
  · exact fun p t => p.2 (t.upper h p.1)
  · intro p t
    apply p.2
    rw [StrictDetector.strict m h z t p.1]
    exact h.idem _
  · exact fun p t => p (UniquePoint.last h m i t)
  · intro p t
    apply p.2
    rw [t.expansive h m p.1]
    exact h.idem _
  · exact UniquePoint.extremes h m i
  intro p
  have e := h.ap p.2 (u.const TOP)
  rw [h.compose] at e
  exact p.1.upper h e

theorem closures (r : Base b s) : Conservative s Work.Fixed.closures := by
  apply compile r
  · intro c k σ
    simp only [Work.Fixed.closures,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;>
      simp [one,supports,Named.Fragment,Named.Supports,Work.Fixed.native,Work.closed]
  intro A _ u _ m h i z c k σ
  simp only [Work.Fixed.closures,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl <;>
    simp only [Named.Sound,one,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      yes m,no m,eq,nle m,closed m h,m.comp,m.ap]
  · exact fun p => p.2.closed h m i p.1
  · intro p t
    apply p.2
    rw [t.closed h m i p.1]
    exact h.idem _
  intro p t
  apply p.2
  rw [t.idempotent h p.1,t.idempotent h p.1]
  exact h.idem _

theorem viaClosure (r : Base b s) : Conservative s Work.Fixed.native.viaClosure := by
  apply compile r
  · intro c k σ
    simp only [Port.viaClosure,unary,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [one,supports,Named.Fragment,Named.Supports,Work.Fixed.native]
  intro A _ u _ m h i z c k σ
  simp only [Port.viaClosure,unary,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Named.Sound,one,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq,
      yes m,no m,eq,nle m,m.invoke V,m.invoke Y,m.invoke L,m.invoke R,m.left,m.right]
  · exact (UniquePoint.closure h m i _).mp
  · exact (UniquePoint.closure h m i _).mpr
  · exact fun p t => p ((UniquePoint.closure h m i _).mpr (h.antisymm (h.greatest m _) t))
  · intro p t
    apply p
    rw [(UniquePoint.closure h m i _).mp t]
    exact h.idem _
  · exact (UniquePoint.left h i _).mp
  · exact (UniquePoint.left h i _).mpr
  · exact (UniquePoint.right h i _).mp
  exact (UniquePoint.right h i _).mpr

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
