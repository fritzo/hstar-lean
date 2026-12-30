module

public import Hstar.Oracle.LocalMeaning
public import Hstar.Oracle.LocalSpelling
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Exact native equations for guarded entailments
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open DataTerms Generation Sequent Spelling
open Reflection.Finite (Alphabet)
open Formal (push pointwise first second)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div

namespace LocalData
variable {a : Alphabet}

/-- The finite comparison program for the data recognized by the fixed diagonal. -/
def restrict (a : Alphabet) := selectorTerm ▹ a.orbitTerm

theorem restrict_at (a : Alphabet) :
    value (restrict a) = guard (orbit (value a.z) (value a.s)) := by
  rw [restrict,value_app,Finite.value_orbit]
  rfl

def consequence (h : a.OrbitValid) (p q : Raw) := Entails h (parse a p) (parse a q)

theorem consequence_at (h : a.OrbitValid) (p q : Raw) :
    consequence h p q ↔ ∀ e, Truth h (parse a p) e → Truth h (parse a q) e := Iff.rfl

theorem eq_at (h : a.OrbitValid) (x y : Term) (e : Completion) :
    Truth h (parse a (Raw.eq x y)) e ↔ app (value x) e = app (value y) e := by
  rw [parse_eq_eq,eqTruth]
  rfl

theorem truth_at (h : a.OrbitValid) (e : Completion) :
    Truth h (parse a Raw.unit) e := Finite.unit_at _ e

theorem equation (h : a.OrbitValid) (x y : Term) :
    consequence h Raw.unit (Raw.eq x y) ↔ value x = value y := by
  rw [consequence_at]
  constructor
  · intro d
    exact ext_app fun e => (eq_at h x y e).mp (d e (truth_at h e))
  intro d e _
  exact (eq_at h x y e).mpr (by rw [d])

theorem guarded (h : a.OrbitValid) (x y : Term) :
    consequence h (data a) (Raw.eq x y) ↔
      value (restrict a ▹ x) = value (restrict a ▹ y) := by
  rw [consequence_at,value_app,value_app,restrict_at]
  have g := guard_exact (orbit_enumerates _ _) h.toOrbitSplit.selectable
  have u (e : Completion) : Truth h (parse a (data a)) e ↔
      ∃ n, Generation.run (value a.z) (value a.s) n = e := domain_at h e
  constructor
  · intro d
    have k := fun e m => (eq_at h x y e).mp (d e ((u e).mpr m))
    exact le_antisymm ((g _ _).mpr fun e m => (k e m).le)
      ((g _ _).mpr fun e m => (k e m).ge)
  intro d e m
  exact (eq_at h ..).mpr (le_antisymm ((g _ _).mp d.le _ ((u e).mp m))
    ((g _ _).mp d.ge _ ((u e).mp m)))

def zero (x : Term) := Raw.eq x .bottom

theorem zero_at (h : a.OrbitValid) (x : Term) (e : Completion) :
    Truth h (parse a (zero x)) e ↔ app (value x) e = BOT := by
  rw [zero,eq_at,value_bot,bot_apply]

theorem order_iff (x y : Term) : value (x.join y) = value y ↔ value x ≤ value y := by
  rw [Term.join,value_app,value_app,show value .j = embed (Algebra.denote Term.j) from rfl,
    j_apply,sup_eq_right]

theorem kernel (h : a.OrbitValid) (x y : Term) :
    consequence h (zero x) (zero y) ↔
      value (y.join (Term.div ◆ x)) = value (Term.div ◆ x) := by
  rw [consequence_at,order_iff,value_comp,Merge.value_div,Kernel.consequence]
  simp only [zero_at]

end LocalData

end Hstar.Observation.Completion.Reflection
