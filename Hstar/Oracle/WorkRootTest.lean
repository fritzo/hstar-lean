module

public import Hstar.Oracle.WorkRuleTruth
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkFiniteSeparator

/-! # Compiling a shared environment and independent witnesses to one equation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Shallow.Basis (concrete hd_pair tl_pair)
open Formal (first second pointwise push)
open DataTerms (value value_app value_comp value_bot)
open Merge (value_first value_second value_top pair_at)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Completion.embed (⊥ : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop}

/-- A test with one shared environment and one auxiliary witness. -/
def Satisfies (M : Completion → Prop) (t : Term) (x : Completion) :=
  ∃ w, M w ∧ Holds 0 (app (value t) (pair x w))

def signedTest (negated : Bool) (t : Term) :=
  if negated then pointwise (Merge.promoteBase ◆ t ◆ first) second else t ◆ first

theorem signedTest_at (m : ClosedPrograms M) (x : Completion) (n : Bool) (t : Term) :
    Satisfies M (signedTest n t) x ↔ Atom.signed n (Holds 0 (app (value t) x)) := by
  cases n
  · simp only [Satisfies,signedTest,Bool.false_eq_true,↓reduceIte,value_comp,
      comp_apply,value_first,hd_pair,Atom.signed]
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨BOT,m.finite _,h⟩⟩
  simp only [Satisfies,signedTest,↓reduceIte,Merge.point_at,value_comp,comp_apply,
    value_first,value_second,hd_pair,tl_pair,Atom.signed]
  exact promote_witness m _

def Atom.test (a : Atom) (flip : Bool) := signedTest (a.parts.1 ^^ flip)
  (push (point a.parts.2.1) (point a.parts.2.2))

theorem Atom.test_at (m : ClosedPrograms M) (x : Completion) (a : Atom) (flip : Bool) :
    Satisfies M (a.test flip) x ↔ signed flip (a.meaning (valuation x)) := by
  rw [test,signedTest_at m,pair_at,Holds,hd_pair,tl_pair,evaluated,evaluated,meaning]
  cases flip <;> cases a.parts.1 <;> simp [signed]

def both (t u : Term) := Merge.conjunction
  (t ◆ push first (first ◆ second))
  (u ◆ push first (second ◆ second))

theorem both_at (m : ClosedPrograms M) (x : Completion) (t u : Term) :
    Satisfies M (both t u) x ↔ Satisfies M t x ∧ Satisfies M u x := by
  simp only [Satisfies,both,Merge.conjunction_at,value_comp,comp_apply,pair_at,
    value_first,value_second,hd_pair,tl_pair]
  constructor
  · rintro ⟨w,hw,h,k⟩
    exact ⟨⟨_,m.ap m.hd hw,h⟩,_,m.ap m.tl hw,k⟩
  rintro ⟨⟨v,i,h⟩,w,j,k⟩
  exact ⟨pair v w,m.pairing i j,by rwa [hd_pair],by rwa [tl_pair]⟩

def chain : List Atom → Term → Term
  | [], t => t
  | a :: l, t => both (a.test false) (chain l t)

theorem chain_at (m : ClosedPrograms M) (x : Completion) (l : List Atom) (t : Term) :
    Satisfies M (chain l t) x ↔ l.Forall (Atom.meaning (valuation x)) ∧ Satisfies M t x := by
  induction l with
  | nil => exact ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩
  | cons a l ih =>
    rw [chain,both_at m,Atom.test_at m,ih]
    simp [List.forall_iff_forall_mem,Atom.signed,and_assoc]

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
