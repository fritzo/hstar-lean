module

import Hstar.Oracle.AppliedChain
public import Hstar.Oracle.CofinalTest
public import Hstar.Oracle.AppliedScales
import Hstar.Oracle.AppliedAcceleration

/-! # A fixed assertion for the axiom of universes

The new assertion suffices for all the earlier depths. Its soundness
theorem explicitly assumes cofinal universes in the ambient set model.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Cofinal
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
open Work Work.Signed
open Indexed (Rule Named single)
open Indexed.Graded (request request_valid unbounded proper proper_of)
open Scales (basic base)
variable {A : Type} {o : Ops A} {z : A} {b : Bool} {s : Bundle} {a : Claim}
variable {p : Sentence} {n : Nat}
universe u

def acceptsAt := (conditions basic).meet (compile request)
def premise := (acceptsAt.meet Recursion.stages.ex).ex
def theory (b : Bool) := Presents.full b premise

theorem accepts_iff (o : Ops A) (z : A) :
    acceptsAt.holds o (single z) ↔ Witness o z ∧ holds (edge o z) cofinal := by
  rw [acceptsAt,Form.holds,conditions_iff,compile_closed]
  constructor
  · rintro ⟨⟨k,d⟩,r⟩
    obtain ⟨l,q⟩ := (request_valid _ _ (base k d)).mp r
    exact ⟨⟨k,fun t i => (Indexed.Selection.iff ..).mpr l t (subset i)⟩,q⟩
  rintro ⟨h,q⟩
  have j : basic ⊆ laws := by
    intro r
    simp only [basic,laws,List.mem_cons,List.not_mem_nil]
    tauto
  exact ⟨⟨h.1,fun r i => h.2 r (j i)⟩,(request_valid _ _ h.universeOf.toBasis).mpr ⟨h.selection,q⟩⟩

theorem same (o : Ops A) : premise.true o ↔ (Stronger.premise cofinal).true o := by
  rw [premise,Form.true,Form.holds_ex,Stronger.premise_iff]
  apply exists_congr
  intro z
  rw [Form.holds,Form.holds_ex]
  exact and_congr (accepts_iff o z) (exists_congr fun _ => Recursion.stages_iff ..)

theorem interchangeable (b : Bool) (s : Bundle) (a : Claim) :
    Proves (theory b ++ s) a ↔ Proves (Stronger.theory b cofinal ++ s) a :=
  Presents.equivalent same

theorem conservative (b : Bool) :
    Conservative (theory b) (Detector.shortcuts ++ Support.signs) :=
  Presents.accelerates b (fun o k => Stronger.induction _ o ((same o).mp k))

theorem translate (b : Bool) (d : Derivation cofinal p) :
    Proves (theory b) (Key.query (Stronger.conclusion cofinal p)) := by
  simpa using (interchangeable b [] _).mpr (by simpa [Stronger.goal] using Stronger.translate b d :
    Proves (Stronger.theory b cofinal ++ []) (Key.query (Stronger.conclusion cofinal p)))

theorem sound (h : holds Hierarchy.relation.{u} cofinal) (b : Bool) : Certified (theory b) := by
  apply Presents.full_ok
  apply (same ..).mpr
  have k : assume (Key.query (Stronger.premise cofinal)) ∈
      Stronger.theory b cofinal := List.mem_append_right _ (.head _)
  exact (Key.valid _).mp ((Proves.fire k (fun _ => .k) (fun _ i => nomatch i)).sound
    (Stronger.sound h b))

theorem reads (n : Nat) (o : Ops A) (h : premise.true o) :
    (Stronger.premise (chain n)).true o := by
  obtain ⟨w,⟨g,j⟩,k⟩ := (Stronger.premise_iff o _).mp ((same o).mp h)
  exact (Stronger.premise_iff o _).mpr ⟨w,⟨g,cofinal_chain g.universeOf.zfc j n⟩,k⟩

theorem replay (d : Proves (Scales.theory b n ++ s) a) : Proves (theory b ++ s) a :=
  Stronger.replay (fun o => reads _ o) ((Scales.interchangeable ..).mp d)

theorem finite (b : Bool) (d : Derivation (tower n) p) :
    Proves (theory b) (Key.query (Stronger.conclusion (tower n) p)) := by
  have j := Scales.transfer (Nat.le_succ n) d b
  simpa using replay (s := []) (n := n) (by simpa using j :
    Proves (Scales.theory b n ++ []) (Key.query (Stronger.conclusion (tower n) p)))

/-- An ordinary table can mark more objects than any set contains. -/
def properClass := ((conditions basic).meet (compile (unbounded.meet proper).ex)).ex

theorem proper_class (b : Bool) : Proves (theory b) (Key.query properClass) := by
  have i : core b ⊆ theory b := List.Subset.trans (fun _ j => List.mem_append_left _ j)
    (Presents.subset b)
  have e : assume (Key.query premise) ∈ theory b := List.mem_append_right _ (.head _)
  apply (Key.derive_iff i _).mpr
  apply derive i ((Key.derive_iff i _).mp (.fire e (fun _ => .k) (fun _ j => nomatch j)))
  intro A _ o h
  rw [premise,Form.true,Form.holds_ex] at h
  obtain ⟨z,k⟩ := h
  have j : acceptsAt.holds o (single z) := k.1
  rw [acceptsAt,Form.holds,conditions_iff,compile_closed,Indexed.Graded.request,Rule.true_ex] at j
  obtain ⟨⟨g,l⟩,p,m⟩ := j
  rw [properClass,Form.true,Form.holds_ex]
  refine ⟨z,?_⟩
  change ((conditions basic).meet _).holds o (single z)
  rw [Form.holds,conditions_iff,compile_closed,Rule.true_ex]
  exact ⟨⟨g,l⟩,p,m,proper_of _ _ (base g l) _ m⟩

end Hstar.Observation.Completion.Reflection.FirstOrder.Applying.Cofinal
