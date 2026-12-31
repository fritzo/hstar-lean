module

public import Hstar.Oracle.GraphEvaluation
public import Hstar.Oracle.CallbackRows
import Hstar.Oracle.GraphRepresentation
public import Hstar.Oracle.HenkinQuotient
import Hstar.Oracle.HenkinComplete
public import Hstar.Oracle.GraphHorn
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder

/-! # Exact strength of a direct graph assertion

For every finite list of sentences the extra ground fact is sound
exactly when the list is syntactically consistent. Its conditional
consequences in the original language admit no extra deductions.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership Henkin Work
open DataTerms (value)
open Formal (first push)
open Shallow.Basis (hd_pair)
local notation "D" => Hstar.Membership.Proof
variable {t : List Sentence} {p : Sentence} {b : Bool} {s : Bundle}

theorem assertion_true :
    (assertion t p).True ↔ (∃ z, satisfies z t) ∧ ∀ z, satisfies z t → interpret z Fin.elim0 p := by
  rw [assertion,((exists_at t).meet ((model_at first t).imp (state_at first p)).all).valid]
  simp only [first_value,hd_pair,forall_const]

theorem certified_models : Certified (theory b t) ↔ ∃ z, satisfies z t := by
  have h := (exists_at t).valid
  rw [forall_const] at h
  constructor
  · intro i
    exact h.mp (i _ (List.mem_append_right _ (.head _)) (fun _ => .k) trivial)
  intro i
  apply (core_certified b).append
  exact certified_cons (fun _ _ => h.mpr i) Work.nil

theorem core_in (b : Bool) (t : List Sentence) : core b ⊆ theory b t :=
  fun _ i => List.mem_append_left _ i

theorem fact_in (b : Bool) (t : List Sentence) : fact t ∈ theory b t :=
  List.mem_append_right _ (.head _)

theorem use_guard {z : Completion} (h : Certified s)
    (d : Proves s (seq (model .identity t) (state .identity p))) (m : satisfies z t) :
    interpret z Fin.elim0 p := by
  have i := ((seq_iff _ _).mp (d.sound h)).2.2 z
  simp only [(model_at ..).2,(state_at ..).2,show app (value .identity) z = z from identity_apply _] at i
  exact i m

/-- A finite or countable quotient can reuse the test on names. -/
def data (c : Chain) : DataPrograms c.Domain :=
  let A := DataPrograms.iterates Shallow.Splits.identity
  { point := fun x => A.point x.out
    enum := ⨆ x : c.Domain, Callbacks.pt A x.out
    test := A.test
    enumerate := fun p => by simp only [Callbacks.pt,iSup_app_left,Generation.box_at]
    same := fun _ => A.same _
    diff := fun _ _ h => A.diff _ _ fun k => h (Quotient.out_injective k) }

theorem realizes (i : Good t) : ∃ z, satisfies z t := by
  obtain ⟨c,m⟩ := Henkin.model i
  exact ⟨_,(encode_iff (data c) _ (c.name 0) _).mpr m⟩

theorem certified_iff : Certified (theory b t) ↔ Good t := by
  refine ⟨fun h p i j => ?_,fun k => certified_models.mpr (realizes k)⟩
  obtain ⟨_,m⟩ := certified_models.mp h
  exact use_guard h (guarded (core_in b t) j _) m
    (use_guard h (guarded (core_in b t) i _) m)

theorem complete (h : ∀ z, satisfies z t → interpret z Fin.elim0 p) : Nonempty (D t p) := by
  by_cases i : Good (p.neg :: t)
  · obtain ⟨z,m,k⟩ := realizes i
    exact (k _ (.head _) (h z ⟨m,fun q j => k q (.tail _ j)⟩)).elim
  exact ⟨.dne (Classical.choice (refute i))⟩

theorem conditional (h : Certified s) (d : core b ⊆ s) :
    Proves s (seq (model .identity t) (state .identity p)) ↔ Nonempty (D t p) :=
  ⟨fun i => complete fun _ => use_guard h i,fun ⟨i⟩ => guarded d i _⟩

theorem exact (h : Certified s) (d : core b ⊆ s) (m : fact t ∈ s) :
    Proves s (assertion t p) ↔ Nonempty (D t p) :=
  ⟨fun i => complete (assertion_true.mp (i.sound h)).2,fun ⟨i⟩ => translate d m i⟩

end Hstar.Observation.Completion.Reflection.Direct
