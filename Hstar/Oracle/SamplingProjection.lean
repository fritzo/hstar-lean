module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.OrbitSplit
public import Hstar.Oracle.RecursiveGuard
public import Hstar.Oracle.Sampling
import Hstar.Oracle.OrbitData
import Hstar.Oracle.SamplingMask

/-! # Pointwise projections and their domains
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

namespace Samples

open Shallow
variable {r f g x : Completion}

/-- The points on which every projected function agrees with its input. -/
def Domain (r x : Completion) := Reads r x x

/-- The comparison on fixed evaluations determines the entire output. -/
def Restriction (r : Completion) := Guards (Domain r) r

theorem domain_iff : Domain r x ↔ ∀ f, app (app r f) x = app f x := reads_iff

theorem sufficient {D : Completion → Prop} (g : Guards D r)
    (e : ∀ x, D x → Domain r x) : Restriction r :=
  fun f t => ⟨fun h _ u => Reads.atPoint u h,fun h => (g f t).mpr fun x k => h x (e x k)⟩

theorem Restriction.samples (h : Restriction r) : Exact r :=
  of_subset h fun x u => ⟨x,u⟩

theorem Restriction.compare (h : Restriction r) (f g : Completion) :
    app r f = app r g ↔ ∀ x, Domain r x → app f x = app g x :=
  ⟨fun e x u => le_antisymm ((h f g).mp e.le x u) ((h g f).mp e.ge x u),
   fun e => le_antisymm ((h f g).mpr fun x u => (e x u).le) ((h g f).mpr fun x u => (e x u).ge)⟩

theorem Restriction.idem (h : Restriction r) : comp r r = r := by
  apply ext_app
  intro f
  rw [comp_apply,h.compare]
  exact fun x d => domain_iff.mp d f

theorem Restriction.pull (h : Restriction r) (u : app r f = app r g) (t : Completion) :
    app r (comp t f) = app r (comp t g) := by
  rw [h.compare]
  intro x d
  rw [comp_apply,comp_apply,(h.compare ..).mp u _ d]

theorem all : Restriction I := sufficient identity fun _ _ => rfl

theorem masked (p : Completion) : Restriction (app J (comp DIV p)) := by
  apply sufficient (mask p)
  rintro x ⟨q,d⟩
  exact join_reads.mpr ⟨(join_reads.mp d).1,rfl⟩

theorem fromData {α : Type} (a : DataPrograms α) : Restriction a.restrict := by
  refine sufficient (D := Set.range a.point) ?_ ?_
  · intro f g
    rw [a.restrict_order]
    exact ⟨by rintro u x ⟨i,rfl⟩; exact u i,fun u i => u _ ⟨i,rfl⟩⟩
  rintro _ ⟨i,rfl⟩
  exact domain_iff.mpr fun f => a.restrict_at f i

def diagonal (r t : Completion) := comp (Orbit.shift t) r

theorem diagonal_domain (p t x : Completion) :
    Domain (diagonal p t) x ↔ Reads p (app t x) x := by
  simp only [domain_iff,reads_iff,diagonal,comp_apply,Orbit.shift_at]

theorem diagonal_of {D : Completion → Prop} {p t : Completion} (g : Guards D p)
    (e : ∀ x, D x → Reads p (app t x) x) :
    Restriction (diagonal p t) ∧ comp p (diagonal p t) = p := by
  have u (x : Completion) (d : D x) := (diagonal_domain p t x).mpr (e _ d)
  have k : Guards D (diagonal p t) := by
    intro f g'
    refine ⟨fun h x d => Reads.atPoint (u x d) h,fun h => ?_⟩
    rw [diagonal,comp_apply,comp_apply]
    exact app_mono le_rfl ((g ..).mpr h)
  refine ⟨sufficient k u,ext_app fun f => ?_⟩
  rw [comp_apply]
  exact le_antisymm ((g ..).mpr fun x d => (domain_iff.mp (u x d) _).le)
    ((g ..).mpr fun x d => (domain_iff.mp (u x d) _).ge)

theorem generated {z s k : Completion} (h : OrbitSplit z s k) :
    let g := guard (orbit z s)
    let t := Reflection.Finite.fixedTest k
    Restriction (diagonal g t) ∧ comp g (diagonal g t) = g :=
  diagonal_of (guard_exact (orbit_enumerates z s) h.selectable)
    fun x u => (h.recognizes x).mpr u

end Samples

end Hstar.Observation.Completion
