module

public import Hstar.Oracle.FormulaConversion
public import Hstar.Oracle.SelectionZFC
public import Hstar.Oracle.DetectorSigns
import Hstar.Oracle.IndexedZFC

/-! # One shared assertion for set theory and conservative rule additions -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work Work.Signed
open Hstar.Membership Hstar.Membership.Classes
open Indexed
variable {p : Form 0}

/-- Correctness of an alternative witness specification. -/
structure Presents (p : Form 0) (q : Form 0) : Prop where
  real : p.true concrete
  reads : ∀ {A : Type} [Nonempty A] (o : Ops A), p.true o → q.true o

namespace Presents
variable {q : Form 0} {s : Bundle} {b : Bool}

theorem unpack (j : Presents p q) (h : core b ⊆ s) (a : assume (Key.query p) ∈ s) :
    Proves s (claim q) :=
  derive h ((Key.derive_iff h p).mp (.fire a (fun _ => .k) (fun _ k => nomatch k))) j.reads

theorem zfc (j : Presents p Indexed.premise) (b : Bool) (r : Sentence) :
    let goal := Proves (Key.compact b p) (claim (conclusion r))
    (ZFC.Derivation r → goal) ∧ (goal → holds (belongs Domain.mem.{0}) r) := by
  have d : core b ⊆ Key.compact b p := fun _ k => List.mem_append_left _ k
  refine ⟨fun u => derive d (j.unpack d (List.mem_append_right _ (.head _))) ?_,fun u => ?_⟩
  · exact fun o k => (conclusion_iff o r).mpr ⟨k,fun _ m => u.valid _ m.zfc⟩
  obtain ⟨z,m,_,k⟩ := Indexed.intended
  exact (k r).mp (((conclusion_iff concrete r).mp (claim_iff.mp
    (u.sound ((Key.sound b _).mpr j.real)))).2 z m)

theorem forget (j : Presents p Clock.premise) : Presents p Indexed.premise := by
  refine ⟨j.real,?_⟩
  intro A _ o h
  obtain ⟨z,m,_⟩ := (Clock.premise_iff o).mp (j.reads o h)
  exact (premise_iff _).mpr ⟨z,m⟩

def background (b : Bool) : Bundle :=
  (((core b ++ wiring) ++ Native.bridges) ++ close Ordered.background) ++
    Observed.extra ++ [fact Detector.dichotomy]

def full (b : Bool) (p : Form 0) := background b ++ [assume (Key.query p)]

theorem same (b : Bool) : background b ++ [fact Clock.premise] ⊆ Detector.signed b := by
  intro c k
  simp only [background,Detector.signed,Detector.theory,Acceleration.theory,theory,
    List.mem_append] at k ⊢
  tauto

theorem reverse (b : Bool) : Detector.signed b ⊆ background b ++ [fact Clock.premise] := by
  intro c k
  simp only [background,Detector.signed,Detector.theory,Acceleration.theory,theory,
    List.mem_append] at k ⊢
  tauto

theorem sound (j : Presents p Clock.premise) (b : Bool) : Certified (full b p) :=
  (((Detector.signed_ok b).sub (same b)).sub (fun _ k => List.mem_append_left _ k)).append
    (certified_cons (fun _ _ => (Key.valid p).mpr j.real) Work.nil)

theorem subset (b : Bool) : Key.compact b p ⊆ full b p := by
  intro c k
  simp only [Key.compact,full,background,List.mem_append] at k ⊢
  tauto

theorem conservative (j : Presents p Clock.premise) (b : Bool) :
    Conservative (full b p) (Detector.shortcuts ++ Support.signs) := by
  have a : Conservative (background b ++ [fact Clock.premise]) (Detector.shortcuts ++
      Support.signs) := fun _ k => Detector.all_conservative b _ (List.Subset.trans (reverse b) k)
  have d : core b ⊆ Key.compact b p := fun _ k => List.mem_append_left _ k
  exact Signed.replace a (Signed.lift (subset b) (j.unpack d (List.mem_append_right _ (.head _))))

theorem full_zfc (j : Presents p Clock.premise) (b : Bool) (r : Sentence) :
    let goal := Proves (full b p) (claim (conclusion r))
    (ZFC.Derivation r → goal) ∧ (goal → holds (belongs Domain.mem.{0}) r) := by
  refine ⟨fun u => Signed.lift (subset b) ((j.forget.zfc b r).1 u),fun u => ?_⟩
  obtain ⟨z,m,_,k⟩ := Indexed.intended
  exact (k r).mp (((conclusion_iff concrete r).mp
    (claim_iff.mp (u.sound (j.sound b)))).2 z m)

end Presents

namespace Indexed.Selection

theorem plain : Presents premise Indexed.premise :=
  ⟨certified.mp (sound false),entails⟩

theorem staged : Presents withStages Clock.premise :=
  ⟨certified.mp (stages_ok false),entails_stages⟩

end Indexed.Selection
end Hstar.Observation.Completion.Reflection.FirstOrder
