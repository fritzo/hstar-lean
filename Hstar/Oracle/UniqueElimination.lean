module

public import Hstar.Oracle.DetectorSigns
public import Hstar.Oracle.UniqueCompiler
public import Hstar.Oracle.WorkMaskRules
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.UniquePositive
import Hstar.Oracle.UniqueRetraction
import Hstar.Oracle.UniqueSigned

/-! # A joint elimination theorem for uniqueness and the observer rules -/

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
local notation "M" => Fusion.maskTerm

theorem mask (m : Interprets o s) (h : Observed o) (w : Detector.TwoValued o) (f : A) :
    UniquePoint o (o.post M f) ↔ ¬ Below o (f •ₐ lo) lo := by
  rw [← Detector.first m h w]
  constructor
  · intro u
    have z := u.expansive h m (by
      apply h.lift
      intro x
      rw [m.point I,m.identity,m.mask]
      exact h.right ..)
    apply h.ext
    intro x
    have q := u (o.post M f •ₐ x) (by
      rw [m.mask]
      exact (h.assoc ..).symm.trans (congrArg (Indexed.combine o · x) (h.idem _)))
    rw [q,z,h.top_app]
  intro e
  rw [e]
  exact UniquePoint.of_constant h (t := TOP) h.top_app

theorem masks (r : Base b s) (j : fact Detector.dichotomy ∈ s) :
    Conservative s Fusion.maskUnique := by
  apply Named.compile .unique statement r.core r.bridges r.names r.wiring
  · intro c k σ
    simp only [Fusion.maskUnique,unary,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at k
    rcases k with (rfl|rfl)|(rfl|rfl) <;>
      simp [one,Named.Fragment,Named.Supports,Work.Fixed.native,Work.strict]
  intro A _ u m c k σ
  have h := r.toDetector.observed m
  have w := Detector.iff.mp (m.proof (.fire j (fun _ => .k) (fun _ l => nomatch l)))
  have p (x : Term) : accepts (o := u) (.no .strict x) ↔
      ¬ Below u (u.ap (u.const x) (u.const BOT)) (u.const BOT) := not_congr (strict m x)
  simp only [Fusion.maskUnique,unary,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at k
  rcases k with (rfl|rfl)|(rfl|rfl) <;>
    simp only [Named.Sound,one,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq,yes m,no m,p,strict m,Fusion.mask,m.invoke M,
      mask m h w,not_not] <;> exact id

def rules := Work.Fixed.positive ++ Work.Fixed.signed

theorem eliminate (r : Base b s) : Conservative s rules :=
  Detector.union (Detector.union (introRules r) (elimination r))
    (Detector.union (Detector.union (comparison r) (viaClosure r)) (closures r))

def theory (b : Bool) := Detector.theory b ++ (bridges ++ [StrictDetector.law.fact])

theorem certified (b : Bool) : Certified (theory b) :=
  (Detector.sound b).append (sound.append StrictDetector.sound)

theorem base (e : Detector.theory b ⊆ s) (a : bridges ⊆ s) (l : StrictDetector.law.fact ∈ s) :
    Base b s := by
  have k := Detector.supports b
  exact ⟨⟨⟨List.Subset.trans k.core e,List.Subset.trans k.wiring e,List.Subset.trans k.bridges e,
    List.Subset.trans k.equations e,fun m => k.induction (m.shrink e)⟩,
    List.Subset.trans k.extra e⟩,a,l⟩

theorem all (b : Bool) : Conservative (theory b) (Detector.shortcuts ++ rules) := by
  have r : Base b (theory b) := base (fun _ i => List.mem_append_left _ i)
    (fun _ i => List.mem_append_right _ (List.mem_append_left _ i))
    (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  exact Detector.union r.toDetector.shortcuts_ok (eliminate r)

def signed (b : Bool) := Detector.signed b ++ (bridges ++ [StrictDetector.law.fact])

theorem signed_ok (b : Bool) : Certified (signed b) :=
  (Detector.signed_ok b).append (sound.append StrictDetector.sound)

theorem all_signed (b : Bool) : Conservative (signed b)
    (Detector.shortcuts ++ Support.signs ++ rules ++ Fusion.maskUnique) := by
  have r : Base b (signed b) :=
    base (fun _ i => List.mem_append_left _ (List.mem_append_left _ i))
      (fun _ i => List.mem_append_right _ (List.mem_append_left _ i))
      (List.mem_append_right _ (List.mem_append_right _ (.head _)))
  have j : fact Detector.dichotomy ∈ signed b :=
    List.mem_append_left _ (List.mem_append_right _ (.head _))
  exact Detector.union (Detector.union (r.toDetector.all_ok j) (eliminate r)) (masks r j)

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
