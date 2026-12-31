module

public import Hstar.Oracle.RowFactor
public import Hstar.Oracle.RelationPrograms
import Hstar.Oracle.CallbackRows
public import Hstar.Oracle.GraphEvaluation
public import Hstar.Oracle.MembershipModels
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Exact interpretation on any enumerated datatype

Every external relation can be represented with the same choice of
data and recognizer. Conversely, even a parameter made of arbitrary
programs determines an ordinary structure on its accepted points.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Direct
open Hstar.Membership
open Shallow.Basis (concrete hd_pair tl_pair)
open Generation (box box_at select_box_iff)
variable {α : Type} {z : Completion} {r : α → α → Prop}
  {f : α → Completion} {n : Nat}

structure Represents (z : Completion) (r : α → α → Prop) (f : α → Completion) : Prop where
  inj : Function.Injective f
  carrier : ∀ x, accepts z x ↔ ∃ i, f i = x
  relation : ∀ i j, contains z (f i) (f j) ↔ r i j

namespace Represents
variable (h : Represents z r f)
include h

theorem interpret_iff (v : Fin n → α) (p : Formula n) :
    interpret z (f ∘ v) p ↔ p.trueAt r v := by
  have lift {n : Nat} (v : Fin n → α) (i : α) :
      Fin.cases (f i) (f ∘ v) = f ∘ (Fin.cases i v : Fin (n + 1) → α) := by
    funext k
    cases k using Fin.cases <;> rfl
  induction p with
  | eq => exact h.inj.eq_iff
  | mem => exact h.relation _ _
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | all p ih =>
    rw [interpret,Formula.trueAt]
    constructor
    · intro j i
      apply (ih _).mp
      rw [← lift]
      exact j _ ((h.carrier _).mpr ⟨i,rfl⟩)
    intro j x hx
    obtain ⟨i,rfl⟩ := (h.carrier x).mp hx
    rw [lift]
    exact (ih _).mpr (j i)
  | ex p ih =>
    rw [interpret,Formula.trueAt]
    constructor
    · rintro ⟨x,hx,j⟩
      obtain ⟨i,rfl⟩ := (h.carrier x).mp hx
      rw [lift] at j
      exact ⟨_,(ih _).mp j⟩
    rintro ⟨i,j⟩
    exact ⟨_,(h.carrier _).mpr ⟨i,rfl⟩,by rw [lift]; exact (ih _).mpr j⟩

theorem closed (p : Sentence) : interpret z Fin.elim0 p ↔ holds r p := by
  have a := h.interpret_iff Fin.elim0 p
  rw [show f ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 by funext i; exact i.elim0] at a
  exact a

theorem models_iff (t : List Sentence) :
    satisfies z t ↔ accepts z (snd (snd z)) ∧ models r t :=
  and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => h.closed p

end Represents

def carrier (z : Completion) := {x // accepts z x}
def graph (z : Completion) (i j : carrier z) := contains z i.val j.val

theorem intrinsic (z : Completion) : Represents z (graph z) Subtype.val :=
  ⟨Subtype.val_injective,fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩,
    fun _ _ => Iff.rfl⟩

variable (A : DataPrograms α)
local notation "C" => embed (Algebra.denote Term.c)

def recognize := app C A.restrict

theorem recognize_at (x : Completion) :
    app (recognize A) x = app box x ↔ ∃ i, A.point i = x := by
  rw [recognize]
  have e : app (app C A.restrict) x =
      Generation.select A.enum (app A.test x) := by
    apply ext_app
    intro p
    rw [tran_apply,DataPrograms.restrict,comp_apply,Orbit.shift_at,
      Generation.select,tran_apply]
  refine ⟨fun k => (select_box_iff A.enumerates A.selectable x).mp
    ⟨_,e.symm.trans k⟩,?_⟩
  rintro ⟨i,rfl⟩
  apply ext_app
  intro p
  rw [tran_apply,box_at,A.restrict_at]

def encode (r : α → α → Prop) (i : α) :=
  pair (A.relTable A (Relations.rev r)) (pair (recognize A) (A.point i))

theorem represents (r : α → α → Prop) (i : α) : Represents (encode A r i) r A.point := by
  refine ⟨A.injective,fun x => ?_,fun j k => ?_⟩
  · rw [accepts,encode,fst,snd,tl_pair,hd_pair,recognize_at]
  rw [contains,encode,fst,hd_pair]
  change Callbacks.edge A _ k j ↔ _
  rw [Callbacks.read]
  rfl

theorem encode_iff (r : α → α → Prop) (i : α) (t : List Sentence) :
    satisfies (encode A r i) t ↔ models r t := by
  rw [(represents A r i).models_iff,(represents A r i).carrier]
  refine and_iff_right ⟨i,?_⟩
  rw [encode,snd,snd,tl_pair,tl_pair]

end Hstar.Observation.Completion.Reflection.Direct
