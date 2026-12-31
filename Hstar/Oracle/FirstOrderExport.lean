module

public import Hstar.Oracle.FirstOrderMeaning
import Hstar.Oracle.WorkOrbit

/-! # Export equations by specializing to the identity environment

Composition below is the native composition of the program basis.
It needs no coherence axiom about the operation on the countermodel.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Sequent Work
variable {s : Bundle} {b : Bool} (h : core b ⊆ s)
include h

theorem combine {p q : Form 0} (a : Proves s (claim p)) (d : Proves s (claim q)) :
    Proves s (claim (p.meet q)) :=
  (claim_read h _).mpr ((reads h).logic.pair ((claim_read h _).mp a) ((claim_read h _).mp d))

def unary (x : Exp 1) := x.run (sections lit) (fun _ => (basis Delta.Plain).i)

theorem exportAt {p q : Exp 1} {x y : Term}
    (a : Proves s (claim (.all (.eq p q)))) (i : unary p = lit x) (j : unary q = lit y) :
    Proves s (.eq x y) := by
  have c : Logic (relation s) := (reads h).logic
  have k := c.atTerm ((claim_read h _).mp a) (basis Delta.Plain).i
  rw [Form.plug] at k
  have t : (Fin.cases (basis Delta.Plain).i (lit ∘ Fin.elim0) : Fin 1 → Delta.Plain) =
      fun _ => (basis Delta.Plain).i := by
    funext u
    obtain rfl := Fin.eq_zero u
    rfl
  rw [t,Form.read] at k
  unfold unary at i j
  rw [i,j] at k
  erw [relation,Flat.entail,trivialQ,Flat.erase_eq (U := Delta.Program),
    Flat.erase_eq (U := Delta.Program)] at k
  rw [← equality_exchange h,entails h]
  exact k

omit h in
theorem compose (f g : Term) :
    unary (.post f (.post g (.var 0))) = lit (f.comp g) := by
  change (basis Delta.Plain).dot (lit f) ((basis Delta.Plain).dot (lit g)
    (basis Delta.Plain).i) = _
  rw [(basis Delta.Plain).right]
  rfl

theorem exportCompose {f g x y : Term}
    (a : Proves s (claim (.all (.eq (.post f (.post g (.var 0)))
      (.post x (.post y (.var 0))))))) : Proves s (.eq (f.comp g) (x.comp y)) :=
  exportAt h a (compose f g) (compose x y)

end Hstar.Observation.Completion.Reflection.FirstOrder
