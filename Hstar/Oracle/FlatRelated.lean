module

public import Hstar.Oracle.FlatModel
public import Hstar.Oracle.FlatShape
public import Hstar.Oracle.LocalMeaning
public import Hstar.Oracle.LocalModel
import Hstar.Oracle.CompletedLimits

/-! # Decoding erased programs by comparison with ranked cells

The comparison holds at every completed environment. Conjunction
uses pairing on the erased side and rank-dependent combination on
the other. Rejection of a negated body gives universal quantification.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Flat
open Reflection.Finite (Alphabet)
open LocalData (Syntax tags_valid evaluate Truth)
open Shallow.Basis (concrete)
open Sequent
variable {a : Alphabet} (h : a.OrbitValid)
local notation "T" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "X" => Cell (Bare (Syntax a))
local notation "Y" => Cell (Syntax a)

def Related (x : X) (y : Y) := ∀ e, Decodes (app (evaluate h (erase x)) e) (Truth h y e)

theorem evaluate_push (f g : T) :
    evaluate h ((B).push f g) = concrete.push (evaluate h f) (evaluate h g) :=
  Finite.run_push (tags_valid h) f g

theorem evaluate_atom (f g : T) :
    evaluate h ((B).atom f g) = concrete.atom (evaluate h f) (evaluate h g) := by
  rw [Shallow.Basis.atom,LocalData.evaluateDot,evaluate_push]
  rfl

private theorem unc : DataTerms.value Finite.unc = concrete.unc := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  apply ext_app
  intro y
  rw [Finite.unc_at]
  exact (Cut.OpenModel.body_at f x y).symm

theorem evaluate_all (f : T) :
    evaluate h ((B).all f) = concrete.all (evaluate h f) := by
  rw [Shallow.Basis.all,LocalData.evaluateDot,LocalData.evaluateDot]
  have m : evaluate h ((B).ap (B).unc f) = app (DataTerms.value Finite.unc) (evaluate h f) :=
    Finite.run_ap (tags_valid h) (B).unc f
  rw [m,unc]
  rfl

theorem evaluate_negative (f : T) :
    evaluate h (negative f) = concrete.all (concrete.dot (evaluate h f) concrete.tl) := by
  rw [negative,evaluate_all,LocalData.evaluateDot,
    show evaluate h (B).tl = concrete.tl from Finite.run_tl (tags_valid h)]
  rfl

namespace Related

theorem eq (f g : T) : Related h (Cell.eq (U := Bare T) f g) (Cell.eq f g) := by
  intro e
  erw [erase_eq (U := T) f g,evaluate_atom]
  rw [decodes_atom_iff]
  exact propext (LocalData.eqTruth h f g e)

variable {h} {x x' : Cell (Bare (Syntax a))} {y y' : Cell (Syntax a)}

theorem pull (i : Related h x y) (f : T) : Related h (x.pull f) (y.pull f) := by
  intro e
  erw [erase_pull (U := T) x f,LocalData.evaluateDot]
  have p : Truth h (y.pull f) e ↔ Truth h y (app (evaluate h f) e) :=
    Finite.pull_at (tags_valid h) y f e
  rw [propext p]
  exact decodes_dot_iff.mpr (i _)

theorem meet (i : Related h x y) (j : Related h x' y') :
    Related h (x.meet x') (y.meet y') := by
  intro e
  rw [erase_meet,evaluate_push,propext (LocalData.meetTruth h y y' e)]
  exact decodes_push (i e) (j e)

theorem neg (i : Related h x y) : Related h x.neg y.neg := by
  intro e
  have p : Truth h y.neg e ↔ ¬ Truth h y e := Finite.neg_at (tags_valid h) y e
  rw [erase_neg,evaluate_negative,propext p]
  exact decodes_neg (i e)

theorem all (i : Related h x y) : Related h x.all y.all := by
  intro e
  have p : Truth h y.all e ↔ ∀ t, Truth h y (pair t e) := Finite.all_at (tags_valid h) y e
  have m := p.trans (forall_congr' fun _ => not_not.symm)
  rw [erase_all,evaluate_all,evaluate_negative,propext m]
  exact decodes_all (F := fun t => ¬ Truth h y (pair t e)) fun t => decodes_neg (i _)

theorem imp (i : Related h x y) (j : Related h x' y') :
    Related h (arrow x x') (arrow y y') := (i.meet j.neg).neg

theorem bind (i : Related h x y) (j : Related h x' y') :
    Related h (bound x x') (bound y y') := ((i.pull (B).hd).imp j).all

theorem form (i : Related h x y) : Form (evaluate h (erase x)) := fun e => ⟨_,i e⟩

theorem holds (i : Related h x y) (e : Completion) :
    Holds (evaluate h (erase x)) e ↔ Truth h y e := (i e).holds

theorem seq_iff (i : Related h x y) (j : Related h x' y') :
    Seq (evaluate h (erase x)) (evaluate h (erase x')) ↔ LocalData.Entails h y y' :=
  ⟨fun u e => u.transfer (i e) (j e),
    fun u => ⟨i.form,j.form,fun e d => (j.holds e).mpr (u e ((i.holds e).mp d))⟩⟩

end Related
end Hstar.Observation.Completion.Reflection.Flat
