module

public import Hstar.Oracle.FoldPairRules
import Hstar.Oracle.ClassicalLogic
public import Hstar.Oracle.PositiveBounds
public import Hstar.Oracle.SingleLists
import Hstar.Oracle.SingleBasis

/-! # One-sided and two-sided transfer for reading the two projections
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace FoldPair
open Flat UnaryHorn Mixed
open Loop.Ground (conversion scott_decoder scott)
open Delta (alphabet)
variable {h : Unit → Delta.Program → Prop} {b : Bool}

def core (b : Bool) (a : Clause Unit) := rules b ++ [a]
def localJoin (b : Bool) := Leibniz.extend (core b LocalJoin.collectRule)
def vanish (b : Bool) := Leibniz.extend (core b Annihilator.collectRule ++ [Double.separation])

def small (k : Clause Unit) := Raw.restricted k && k.boundedBy 2 &&
  decide (k.equations = 0) && decide (k.inputs.length ≤ 2)

theorem shape (b : Bool) :
    (core b LocalJoin.collectRule).all small = true ∧ (core b LocalJoin.collectRule).length = 11 ∧
    (Double.separation :: core b Annihilator.collectRule).all small = true ∧
    (Double.separation :: core b Annihilator.collectRule).length = 12 := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem recover {a : Clause Unit} (d : Closed (core b a) h) : Closed (Single.core a) h := by
  have z : Closed (rules b) h := fun c i => d c (List.mem_append_left _ i)
  intro c i
  rcases List.mem_append.mp i with i | i
  · exact forward z c i
  exact d c (List.mem_append_right _ i)

theorem restore {a : Clause Unit} (d : Closed (Leibniz.original a) h)
    (u : b = false → unpair h) : Closed (core b a) h := by
  have m : Closed (Leibniz.ordinary ++ Leibniz.suffix a) h :=
    fun c j => d c ((Leibniz.reorder a c).mp j)
  have l : Closed Leibniz.ordinary h := fun c j => m c (List.mem_append_left _ j)
  have o : Closed Single.previous h := by
    intro c j
    rcases List.mem_cons.mp j with rfl | j
    · exact m _ (List.mem_append_right _ (.tail _ (.head _)))
    exact Leibniz.equivalence.mpr l _ j
  intro c j
  rcases List.mem_append.mp j with j | j
  · exact backward (Single.reverse o) u _ j
  obtain rfl := List.mem_singleton.mp j
  exact m _ (List.mem_append_right _ (.head _))

theorem exact (s : List Rule) (p : Mixed.Fact) :
    Derives (present (rules true) s) p ↔ Derives (present Single.rules s) p := by
  apply replace_core _ (fun _ j => (Single.bounds j).2.2.1)
    (fun _ => ⟨forward,fun i => backward i (by simp)⟩)
  intro c j
  have k := List.all_eq_true.mp (shape true).1 c (List.mem_append_left _ j)
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at k
  exact k.1.2

theorem transfer (a : Clause Unit) (xs : Presentation) {q : Term}
    (i : (library (xs ++ Leibniz.original a)).Derives () q) :
    (library (xs ++ core b a)).Derives () q := by
  apply (proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder) _ () q).mpr
  intro h d
  apply (proof_iff (a := LocalData.tags alphabet) (conversion scott_decoder)
    (xs ++ Single.core a) () q).mp (Single.transfer a xs i) h
  have j : Closed (core b a) h := fun _ k => d _ (List.mem_append_right _ k)
  intro c k
  rcases List.mem_append.mp k with k | k
  · exact d _ (List.mem_append_left _ k)
  exact recover j _ k

open Hstar.Algebra
open Audit.Calculation (Endpoints Rearranges positive)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

theorem local_of_algebra (project : Bool) {lo hi : D} (b : Endpoints D lo hi)
    (e : Audit.Calculation.Exchange D) (a : Rearranges D)
    (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (h : D → Prop)
    (t : Mixed.Algebraic.closed h ((core project LocalJoin.collectRule).map Mixed.plain))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    h v(Spell.target scott .j q.encode) := by
  exact Mixed.Algebraic.realize h (positive b e a l) t
    (transfer (q := Spell.target scott .j q.encode) LocalJoin.collectRule [] (LocalJoin.source i))

theorem vanish_of_algebra (project : Bool) {lo hi : D} (b : Endpoints D lo hi)
    (e : Audit.Calculation.Exchange D) (a : Rearranges D)
    (l : ∀ x : D, v(Audit.Short.blue) ⬝ v(.identity) ⬝ x = x)
    (h : D → Prop)
    (t : Mixed.Algebraic.closed h
      ((Double.separation :: core project Annihilator.collectRule).map Mixed.plain))
    {Γ : Power.Ctx} {q : Power.Source.Formula Γ} (i : Power.Source.Proof [] q) :
    h v(Annihilator.Literal.target Delta.alphabet q.encode) := by
  exact Mixed.Algebraic.realize h (positive b e a l) t
    (transfer (q := Annihilator.Literal.target Delta.alphabet q.encode)
      Annihilator.collectRule [Double.separation] (Annihilator.source i))

end FoldPair

end Hstar.Observation.Completion.Reflection
