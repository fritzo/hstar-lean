module

public import Hstar.Oracle.AppliedStages
import Hstar.Oracle.AppliedStageModel
public import Hstar.Oracle.CompactSelection
public import Hstar.Oracle.StageTheory

/-! # Derive algebraic shortcuts from callable sets -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Work.Signed
open Hstar.Membership Hstar.Membership.Classes
open Indexed (Induction)
namespace Presents

theorem full_ok {p : Form 0} (v : p.true concrete) (b : Bool) : Certified (full b p) :=
  (((Detector.signed_ok b).sub (same b)).sub (fun _ k => List.mem_append_left _ k)).append
    (certified_cons (fun _ _ => (Key.valid p).mpr v) Work.nil)

theorem supports {p : Form 0} (b : Bool)
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → Induction o) :
    Detector.Supports b (full b p) := by
  have d : core b ⊆ full b p := List.Subset.trans
    (fun _ k => List.mem_append_left _ k) (subset b)
  refine ⟨⟨d,?_,?_,?_,?_⟩,?_⟩
  · exact fun _ i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ i)))))
  · exact fun _ i => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ i))))
  · exact fun _ i => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ i)))
  · intro A _ o m
    have a : assume (Key.query p) ∈ full b p := List.mem_append_right _ (.head _)
    exact h _ (m.proof ((Key.derive_iff d _).mp (.fire a (fun _ => .k) (fun _ k => nomatch k))))
  exact fun _ i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ i))

theorem accelerates {p : Form 0} (b : Bool)
    (h : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → Induction o) :
    Conservative (full b p) (Detector.shortcuts ++ Support.signs) :=
  (supports b h).all_ok (List.mem_append_left _ (List.mem_append_right _ (.head _)))

end Presents

namespace Applying.Recursion

def theory (b : Bool) := Presents.full b premise

theorem sound (b : Bool) : Certified (theory b) := Presents.full_ok valid b

theorem conservative (b : Bool) :
    Conservative (theory b) (Detector.shortcuts ++ Support.signs) :=
  Presents.accelerates b induction

theorem reads (b : Bool) : Proves (theory b) (claim premise) :=
  (Key.derive_iff (Presents.supports (p := premise) b induction).core _).mp
    (.fire (List.mem_append_right _ (.head _)) (fun _ => .k) (fun _ k => nomatch k))

theorem induction_proof (b : Bool) : Proves (theory b) (claim Indexed.Clock.inductionLaw) :=
  derive (Presents.supports b induction).core (reads b)
    fun o h => (Indexed.Clock.inductionLaw_iff o).mpr (induction o h)

theorem zfc (b : Bool) (p : Sentence) :
    let goal := Proves (theory b) (Key.query (conclusion p))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  constructor
  · intro u
    have a := (Presents.supports (p := premise) b induction).core
    have k := (Key.derive_iff a Applying.premise).mpr (derive a (reads b) weaker)
    exact Signed.replay ((native a).append (assume_iff.mpr k)) (translate b u)
  intro u
  obtain ⟨z,m,_,k⟩ := intended.{0}
  exact (k p).mp (((conclusion_iff concrete p).mp ((Key.valid _).mp
    (u.sound (sound b)))).2 z m)

end Applying.Recursion
end Hstar.Observation.Completion.Reflection.FirstOrder
