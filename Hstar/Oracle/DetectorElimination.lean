module

import Hstar.Oracle.ObserverClosure
public import Hstar.Oracle.WorkSupportRules
public import Hstar.Oracle.ObserverCompiler
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramInduction

/-! # Conservative elimination of existing support and mask clauses -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "Y" => Term.leastFixedPoint
local notation "V" => Term.closure
local notation "D" => Term.div
local notation "I" => Term.identity
local notation "J" => Indexed.combine
variable {A : Type} {o : Ops A} {s : Bundle}

open Work.Signed
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "M" => Fusion.maskTerm
local notation "T" => Support.detector
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixr:55 " ⊔ₐ " => Indexed.combine o
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "d" => o.const D
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y

namespace Detector

theorem eq {x y : Term} :
    NativeLaw.TrueIn o (.eq x y) ↔ o.const x = o.const y := Iff.rfl

theorem localLaws {b : Bool} (r : Supports b s) : Conservative s Support.localLaws := by
  apply compile r
  · intro c k σ
    simp only [Support.localLaws,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [one,two,Native.Fragment,Native.Supported]
  intro A _ u m h i c k σ
  simp only [Support.localLaws,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,one,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,
      eq,m.le,m.comp,m.invoke Y,m.invoke V,m.invoke D,m.invoke L,m.invoke R,
      m.invoke T,m.left,m.right,m.detect,m.join]
  · exact fun _ => h.fixedD m i _
  · exact fun _ => h.before m i _
  · exact fun _ => h.after m i _
  · exact fun _ => h.leftD m i _
  · exact fun _ => h.rightD m i _
  exact fun k => h.interval m i k.1 k.2

theorem compare {b : Bool} (r : Supports b s) : Conservative s Support.compare := by
  apply compile r
  · intro c k σ
    simp only [Support.compare,Work.both,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with (rfl|rfl)|(rfl|rfl) <;>
      simp [two,Native.Fragment,Native.Supported]
  intro A _ u m h i c k σ
  simp only [Support.compare,Work.both,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with (rfl|rfl)|(rfl|rfl) <;>
    simp only [NativeLaw.SoundIn,two,List.forall_iff_forall_mem,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq,
      m.le,m.nle,m.comp,m.invoke M]
  · exact (h.mask_order m ..).mp
  · exact (h.mask_order m ..).mpr
  · exact (not_congr (h.mask_order m ..)).mp
  · exact (not_congr (h.mask_order m ..)).mpr

theorem recursion {b : Bool} (r : Supports b s) : Conservative s Support.recursion := by
  apply compile r
  · intro c k σ
    simp only [Support.recursion,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ground,Work.closed,Native.Fragment,Native.Supported]
  intro A _ u m h i c k σ
  simp only [Support.recursion,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,ground,List.forall_iff_forall_mem,
      List.not_mem_nil,false_implies,implies_true,
      eq,m.closed,m.comp] <;> intro _
  · rw [h.closedT m i]
    exact h.idem _
  all_goals
    apply h.ext
    intro f
    simp only [h.compose,m.point,m.detect,m.left,m.right]
  · exact h.fixedD m i _
  · exact h.leftD m i _
  · exact h.rightD m i _
  · rw [m.post (.app .j I),m.invoke]
    exact h.before m i f
  · rw [m.post (.app .j D),m.invoke]
    exact h.after m i f
  · rw [m.post (.app .j D),m.invoke]
    exact h.detect_join m f

theorem iteration {b : Bool} (r : Supports b s) : Conservative s Support.iteration := by
  apply compile r
  · intro c k σ
    simp only [Support.iteration,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl <;>
      simp [ground,Native.Fragment,Native.Supported]
  intro A _ u m h i c k σ
  simp only [Support.iteration,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,ground,List.forall_iff_forall_mem,
      List.not_mem_nil,false_implies,implies_true,
      eq,m.comp,m.join,m.invoke Y] <;> intro _
  · apply h.ext
    intro f
    rw [h.compose,m.point,m.point,m.point T,m.detect]
    exact h.mask_least m i f
  · apply h.ext
    intro f
    simp only [h.compose,m.point,m.detect]
    exact h.mask_detect m _
  · apply h.ext
    intro f
    rw [h.compose,h.distribute,m.point M,m.point M,m.point (.app .k _),m.const,m.invoke,m.point D]
    exact h.square m f
  · apply h.ext
    intro f
    simp only [h.compose,m.point M,h.top_app]
    exact h.cube m _
  exact h.fixedMask m

end Detector
end Hstar.Observation.Completion.Reflection.FirstOrder
