module

public import Hstar.Oracle.SingleLists
public import Hstar.Oracle.PositiveBounds
import Hstar.Oracle.ClassicalLogic

/-! # Arithmetic over eleven unary clauses without any equality export
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Flat Mixed UnaryHorn
open Loop.Ground (scott conversion scott_decoder)
open Delta (alphabet)
open Hstar.Algebra
open Audit.Calculation (Endpoints Rearranges positive)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

theorem recover {a : Clause Unit} {h : Unit → Delta.Program → Prop}
    (i : Closed (core a) h) : Closed (Leibniz.original a) h := by
  have m := forward (h := h) (fun _ j => i _ (List.mem_append_left _ j))
  have l := (Leibniz.equivalence (h := h)).mp (fun _ j => m _ (.tail _ j))
  intro c j
  rcases List.mem_append.mp ((Leibniz.reorder a c).mpr j) with j | j
  · exact l _ j
  rcases List.mem_cons.mp j with rfl | j
  · exact i _ (List.mem_append_right _ (.head _))
  obtain rfl := List.mem_singleton.mp j
  exact m _ (.head _)

theorem transfer (a : Clause Unit) (xs : Presentation) {q : Term}
    (i : (library (xs ++ Leibniz.original a)).Derives () q) :
    (library (xs ++ core a)).Derives () q := by
  apply (proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) _ () q).mpr
  intro h d
  apply (proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder)
    (xs ++ Leibniz.original a) () q).mp i h
  have j : Closed (core a) h := fun _ k => d _ (List.mem_append_right _ k)
  intro c k
  rcases List.mem_append.mp k with k | k
  · exact d _ (List.mem_append_left _ k)
  exact recover j _ k

theorem local_of_algebra {lo hi : D} (b : Endpoints D lo hi)
    (e : Audit.Calculation.Exchange D) (a : Rearranges D)
    (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (h : D → Prop)
    (t : Mixed.Algebraic.closed h ((core LocalJoin.collectRule).map Mixed.plain))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    h v(Spell.target scott .j q.encode) := by
  exact Mixed.Algebraic.realize h (positive b e a l) t
    (transfer (q := Spell.target scott .j q.encode) LocalJoin.collectRule [] (LocalJoin.source i))

theorem vanish_of_algebra {lo hi : D} (b : Endpoints D lo hi)
    (e : Audit.Calculation.Exchange D) (a : Rearranges D)
    (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (h : D → Prop)
    (t : Mixed.Algebraic.closed h
      ((Double.separation :: core Annihilator.collectRule).map Mixed.plain))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    h v(Annihilator.Literal.target Delta.alphabet q.encode) := by
  exact Mixed.Algebraic.realize h (positive b e a l) t
    (transfer (q := Annihilator.Literal.target Delta.alphabet q.encode)
      Annihilator.collectRule [Double.separation] (Annihilator.source i))

end Single

end Hstar.Observation.Completion.Reflection
