module

public import Hstar.Oracle.ZFCSource
public import Hstar.Oracle.WorkClassTheory
public import Hstar.Oracle.RowTheory
import Hstar.Oracle.RowZFC
import Hstar.Oracle.RowModel
import Hstar.Oracle.WorkExactImage
import Hstar.Oracle.HenkinComplete
import Hstar.Oracle.ClassModel
import Hstar.Oracle.MembershipHull

/-! # Comparing finite presentations of set theory

A reusable criterion separates the existence of a countable well-founded
model from the interpretation of each schema in arbitrary class models.
The row theory meets both obligations.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Graph
open Hstar.Membership Hstar.Membership.Classes
local notation "D" => Hstar.Membership.Proof

structure Presentation (t : List Sentence) : Prop where
  actual : models Domain.mem.{0} t
  sets : ∀ {α : Type} {r : α → α → Prop}, models r t → ZFC (belongs r)

namespace Presentation
variable {t : List Sentence} (h : Presentation t)
include h

theorem certified (b : Bool) : Certified (Founded.theory b t) := by
  obtain ⟨e,w,_,k⟩ := Domain.elementary.{0}
  exact Founded.certified_iff.mpr ⟨e,fun q i => (k q).mpr (h.actual q i),w⟩

theorem proof {p : Sentence} (d : ZFC.Derivation p) : Nonempty (D t p.restrict) :=
  Henkin.complete t p.restrict fun r m => (restriction p r).mpr (d.valid _ (h.sets m))

theorem exact {s : Bundle} {b : Bool} (i : Certified s)
    (j : Founded.theory b t ⊆ s) (p : Sentence) :
    Proves s (target (Founded.assertion t p)) ↔ Nonempty (D t p) := by
  constructor
  · intro a
    let ρ : Power.Env [] := fun v => nomatch v
    have u := (Flat.Annihilator.Feedback.exactly _).mp (a.sound i) ρ
    apply Henkin.complete
    intro α r m
    obtain ⟨f,k⟩ := (h.sets m).infinite
    obtain ⟨e,_,l⟩ := countable_graph r (fun n => (f n).val) (fun _ _ w => k (Subtype.ext w))
    exact (l p).mp ((consequence_iff ρ).mp u.2 e fun q z => (l q).mpr (m q z))
  rintro ⟨a⟩
  exact Founded.translate (b := b) (fun _ k => j (List.mem_append_left _ k))
    (j (List.mem_append_right _ (.head _))) a

theorem transfer (b : Bool) (p : Sentence) :
    let goal := Proves (Founded.theory b t) (target (Founded.assertion t p.restrict))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  have e := h.exact (h.certified b) (List.Subset.refl _) p.restrict
  refine ⟨fun d => e.mpr (h.proof d),fun i => (restriction p Domain.mem.{0}).mp ?_⟩
  obtain ⟨r,_,_,k⟩ := Domain.elementary.{0}
  let ρ : Power.Env [] := fun v => nomatch v
  have u := (Flat.Annihilator.Feedback.exactly _).mp (i.sound (h.certified b)) ρ
  exact (k _).mp ((consequence_iff ρ).mp u.2 r fun q j => (k q).mpr (h.actual q j))

theorem collapse (b : Bool) {p : Sentence} (i : ZFC.Derivation p) (j : ZFC.Derivation (.neg p))
    (x y : Term) : Proves (Founded.theory b t) (.eq x y) := by
  obtain ⟨a⟩ := h.proof i
  obtain ⟨d⟩ := h.proof j
  exact Founded.collapse (b := b) (fun _ k => List.mem_append_left _ k)
    (List.mem_append_right _ (.head _)) a d x y

end Presentation

theorem rows : Presentation Rows.theory := ⟨Rows.model,Rows.zfc⟩

theorem row_transfer (b : Bool) (p : Sentence) :
    let goal := Proves (Founded.theory b Rows.theory)
      (target (Founded.assertion Rows.theory p.restrict))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) :=
  rows.transfer b p

end Hstar.Observation.Completion.Reflection.Work.Graph
