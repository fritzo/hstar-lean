module

import Hstar.Oracle.WorkRetention
public import Hstar.Oracle.OmegaTower
public import Hstar.Oracle.WorkChallenge
import Hstar.Oracle.CompletedClosure

/-! # Local tests for laws about completed programs

No one subalgebra needs to retain all the counterexamples. Even the
quantified hypothesis of fixed point uniqueness admits a local test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Signed.Native
open Shallow.Basis (hd_pair tl_pair)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)

/-- The members of a family need not be nested. -/
structure Cover (family : (Completion → Prop) → Prop) : Prop where
  closed : ∀ {M}, family M → ClosedPrograms M
  contains : ∀ x, ∃ M, family M ∧ M x

variable {family : (Completion → Prop) → Prop}

def CollectivelyAccurate (family : (Completion → Prop) → Prop) :=
  ∀ c : Law, (∀ M, family M → c.validOn M) → c.valid

/-- Exact condition, even for families whose union misses some parameters. -/
theorem collective_iff (m : ∀ {M}, family M → ClosedPrograms M) :
    CollectivelyAccurate family ↔
      ∀ t : Term, Solution (fun _ => True) t → ∃ M, family M ∧ Solution M t := by
  constructor
  · intro h t i
    by_contra j
    apply (denial_iff _ t).mp ((denial t).all_iff.mpr (h _ ?_)) i
    exact fun M k => (denial_iff M t).mpr fun s => j ⟨M,k,s⟩
  intro h c u
  apply c.all_iff.mp
  by_contra j
  obtain ⟨M,k,s⟩ := h _ ((witness c everywhere).mpr j)
  exact (witness c (m k)).mp s (u M k)

namespace Cover
variable (h : Cover family)
include h

theorem laws (c : Law) : c.valid ↔ ∀ M, family M → c.validOn M := by
  refine ⟨fun i _ _ σ _ => i σ,?_⟩
  apply (collective_iff h.closed).mpr _ c
  rintro t ⟨x,_,k⟩
  obtain ⟨M,u,v⟩ := h.contains x
  exact ⟨M,u,x,v,k⟩

theorem both (f x : Completion) : ∃ M, family M ∧ M f ∧ M x := by
  obtain ⟨M,k,w⟩ := h.contains (pair f x)
  have m := h.closed k
  refine ⟨M,k,?_,?_⟩
  · simpa only [hd_pair] using m.ap m.hd w
  · simpa only [tl_pair] using m.ap m.tl w

end Cover

/-- The subalgebra sees no fixed point other than the least one. -/
def UniqueIn (M : Completion → Prop) (f : Completion) :=
  ∀ x, M x → app f x = x → x = app Y f

variable {M : Completion → Prop} {f x : Completion}

/-- A postfixed counterexample generates a fixed one *inside the same algebra*. -/
theorem UniqueIn.upper (u : UniqueIn M f) (m : ClosedPrograms M) (i : M f) (j : M x)
    (e : x ≤ app f x) : x ≤ app Y f :=
  (le_closure f x).trans_eq (u _ (m.ap (m.ap (m.finite _) i) j) (UniqueFix.extend e))

theorem Cover.unique (h : Cover family) (f : Completion) :
    UniqueFix f ↔ ∀ M, family M → M f → UniqueIn M f := by
  refine ⟨fun u _ _ _ _ _ => u.solve,fun k => UniqueFix.iff_upper.mpr fun x e => ?_⟩
  obtain ⟨M,t,i,j⟩ := h.both f x
  exact (k M t i).upper (h.closed t) i j e

def arithmeticFamily (M : Completion → Prop) := ∃ p, Omega.Certificate p ∧ M = Omega.inside p

theorem arithmetic_cover (r : Omega.Reflects) : Cover arithmeticFamily where
  closed := by
    rintro M ⟨p,k,rfl⟩
    exact k.1.terms
  contains x := by
    obtain ⟨p,k,j⟩ := r x
    exact ⟨_,⟨p,k,rfl⟩,j⟩

theorem arithmetic_laws (c : Law) :
    c.valid ↔ ∀ p, Omega.Certificate p → c.validOn (Omega.inside p) := by
  rw [(arithmetic_cover Omega.reflects).laws]
  refine ⟨fun h p k => h _ ⟨p,k,rfl⟩,?_⟩
  rintro h _ ⟨p,k,rfl⟩
  exact h p k

end Hstar.Observation.Completion.Reflection.Work.Signed.Native
