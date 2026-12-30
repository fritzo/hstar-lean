module

public import Hstar.Oracle.WorkAdmit
public import Hstar.Oracle.WorkBridge
import Hstar.Oracle.OrbitMerge
import Hstar.Oracle.LoopDomain
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkAvailable

/-! # Admissible orbit, equality and signed order bridges for the annihilator basis
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat UnaryHorn Sequent Shallow
open Delta (alphabet code red Program Plain)
open Loop.Ground (scott conversion scott_decoder)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Sequent.basis Program
local notation "C" => Sequent.basis Plain
local notation "A" => LocalData.tags alphabet
variable {s : Bundle} {b : Bool} (d : core b ⊆ s)
open Loop (tape)
local notation "R" => tape scott

include d

theorem equality_exchange (x y : Term) :
    Proves s (seq Spell.top (atom x y)) ↔ Proves s (.eq x y) := by
  constructor
  · intro h
    have i : raw Exchange.reflect ∈ s :=
      d (List.mem_map_of_mem (List.mem_append_right _ (.head _)))
    let σ := fun n : ℕ => if n = 0 then x else y
    apply Proves.fire i σ
    intro p j
    obtain rfl := List.mem_singleton.mp j
    exact h
  intro h
  have i : Proves s (ok Spell.top) := test d _ _
  have j : Proves s (.eq (push x x) (push x y)) :=
    .ap (.refl _) h
  have a : Proves s (.eq (atom x x) (atom x y)) := .ap (.refl _) j
  exact .yes (reflexive d Spell.top x i) (.ap (.refl _) a)

theorem orbit (f g : Term) :
    Proves s (seq (Spell.guard scott .num) (atom f g)) ↔
      Proves s (.eq (R ▹ f) (R ▹ g)) := by
  rw [← equality_exchange d,entails d,entails d]
  have c := reads d
  have w := Pairs.compare c.toSteps c.fixed red
  have e := (callback red).exchange c.logic w (code f) (code g)
  erw [entail,entail,General.erase_data,erase_eq (U := Program),erase_eq (U := Program),
    erase_eq (U := Program)] at e
  exact e

omit d

def orbitEquality := both (fun f g => seq (Spell.guard scott .num) (atom f g))
    (fun f g => .eq (R ▹ f) (R ▹ g))

theorem equivalence {p q : Term → Term → Claim}
    (h : ∀ {s b}, core b ⊆ s → ∀ x y, Proves s (p x y) ↔ Proves s (q x y)) :
    Admits (both p q) := by
  intro s b d c i σ
  simp only [both,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · exact (h d (σ 0) (σ 1)).mp
  exact (h d (σ 0) (σ 1)).mpr

theorem orbit_admissible : Admits orbitEquality := equivalence orbit
theorem equality_admissible : Admits equality := equivalence equality_exchange

def orbitOrder := both (fun f g => seq (Spell.guard scott .num) (order f g))
  (fun f g => .le (R ▹ f) (R ▹ g))

theorem orbit_seq (f g : Term) :
    (seq (Spell.guard scott .num) (atom f g)).True ↔
      DataTerms.value (R ▹ f) = DataTerms.value (R ▹ g) :=
  ⟨(orbit_admissible.certified _ (.head _) (fun n => if n = 0 then f else g)),
    (orbit_admissible.certified _ (.tail _ (.head _)) (fun n => if n = 0 then f else g))⟩

open DataTerms (value value_app)

theorem orbit_order (f g : Term) :
    (seq (Spell.guard scott .num) (order f g)).True ↔ value (R ▹ f) ≤ value (R ▹ g) := by
  have h := Loop.restriction Exchange.validOrbit
  rw [Work.order,orbit_seq,value_app,value_app,value_app,join_value]
  exact (h.compare _ _).trans ((forall_congr' fun x => forall_congr' fun _ => by
    rw [sup_app,sup_eq_right]).trans (h _ _).symm)

def orbitNegative := both (fun f g => bad (Spell.guard scott .num) (order f g))
  (fun f g => .nle (R ▹ f) (R ▹ g))

theorem orbitOrder_ok : Certified orbitOrder := certify_both orbit_order

theorem orbitNegative_ok : Certified orbitNegative :=
  certify_both fun x y => not_congr (orbit_order x y)

end Hstar.Observation.Completion.Reflection.Work
