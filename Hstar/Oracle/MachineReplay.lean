module

public import Hstar.Oracle.MachineRules
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.WorkComputation

/-! # Transporting a common state invariant by two uses of one Horn clause -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open TraceTest (machine)
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => Term.c
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)
variable {s : Bundle} {d e f g h r t u x y : Term}

def Beta (s : Bundle) := ∀ {x y}, Delta.code x = Delta.code y → Proves s (.eq x y)

theorem weak (p : Work.Direct.equations ⊆ s) : Beta s :=
  fun {_ _} => Work.Direct.basic p

theorem base {b : Bool} (p : core b ⊆ s) : Beta s := fun {_ _} => Work.equations p

def observer (d x : Term) := C ▹ (machine ▹ d) ▹ x

def square (r d e : Term) := Claim.eq ((B ▹ r) ◆ d) ((L ▹ r) ◆ e)

variable (p : Beta s) (w : forSource d ⊆ s)
include p w

/-- The output `g` is chosen after proving the square. -/
theorem change_state (a : Proves s (square r d e)) (x g : Term) :
    Proves s (.eq (observer d x ▹ (g ◆ r)) (observer e (r ▹ x) ▹ g)) := by
  have n := use_law (w := r) (v := e) w a
  have j := Proves.ap (Proves.ap n (.refl g)) (.refl x)
  refine .trans ?_ (.trans j ?_) <;> apply p <;> apply Delta.red.beta
  · rw [observer,Audit.act,Audit.act,Audit.act,Algebra.c_apply,
      Audit.act _ x,Audit.act _ g,Audit.compose,Audit.act L r,Audit.act C B,
      Algebra.c_apply]
    rfl
  rw [observer,Audit.act _ x,Audit.act _ g,Audit.compose,Audit.act _ g,
    Audit.act _ (r ▹ x),Audit.act C (machine ▹ e),Algebra.c_apply,Audit.act L r,Audit.act C B,
    Algebra.c_apply,Algebra.b_apply]
  rfl

theorem invariant (a : Proves s (square r d e)) (b : Proves s (square t d e))
    (v : Proves s (.eq (r ▹ x) (t ▹ x))) (g : Term) :
    Proves s (.eq (observer d x ▹ (g ◆ r)) (observer d x ▹ (g ◆ t))) :=
  .trans (change_state p w a x g) (.trans (.ap (.ap (.refl _) v) (.refl _))
    (.symm (change_state p w b x g)))

omit p w in
theorem erase {b : Bool} {a : Claim} (k : Detector.Supports b s) (d : Term)
    (h : ∀ t, Beta t → forSource d ⊆ t → Proves t a) : Proves s a := by
  apply (eliminate k (fun _ => d) s (List.Subset.refl _) a).mp
  exact h _ (base (b := b) (fun _ i => List.mem_append_left _ (k.core i)))
    (fun _ i => List.mem_append_right _ i)

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
