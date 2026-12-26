module

public import Hstar.A.Applications
public import Hstar.Church.NumeralCast
import Hstar.Hereditary.CodeUniversal
import Hstar.JoinContinuity
import Hstar.A.Reduction

/-! # A finite first-order interface for the pair binder -/

@[expose] public section

namespace Hstar.EffectiveA

open Observation (Behavior)
open scoped Algebra
section Abstract
open Algebra
variable {D : Type*} [SemilatticeSup D] [OrderedAlgebra D]

def Additive (h : D) : Prop := ∀ x y, h ⬝ (x ⊔ y) = (h ⬝ x) ⊔ (h ⬝ y)

structure Rules (a : D) : Prop where
  lower (f r s : D) : Admissible r s → f ⬝ r ⬝ s ≤ a ⬝ f
  upper (f h z : D) : Additive h →
    (∀ r s, Admissible r s → Additive r → h ⬝ (f ⬝ r ⬝ s) ≤ z) →
    h ⬝ (a ⬝ f) ≤ z

/-- Residual obligations for the generator g are ordinary hypotheses.
In particular no search for proofs of them is hidden in this theorem. -/
theorem closure_of_generator {a g : D} (laws : Rules a)
    (seed : denote .identity ≤ g ⬝ denote .identity ⬝ denote .identity)
    (add : ∀ r s, Admissible r s → Additive r → Additive (g ⬝ r ⬝ s))
    (mul : ∀ r s t u, Admissible r s → Admissible t u →
      comp (g ⬝ r ⬝ s) (g ⬝ t ⬝ u) ≤ g ⬝ comp r t ⬝ comp u s) :
    denote .identity ≤ a ⬝ g ∧ comp (a ⬝ g) (a ⬝ g) = a ⬝ g := by
  have distrib (x y z : D) : (x ⊔ y) ⬝ z = x ⬝ z ⊔ y ⬝ z := OrderedAlgebra.sup_app _ _ _
  have he := seed.trans (laws.lower g _ _ admissible_identity)
  refine ⟨he, le_antisymm ?_ ?_⟩
  · let h := (denote .c : D) ⬝ denote .b ⬝ (a ⬝ g)
    have act (f : D) : h ⬝ f = comp f (a ⬝ g) := Algebra.c_apply _ _ _
    have ha : Additive h := by
      intro x y
      apply Algebra.ext
      intro w
      rw [act, act, act, Algebra.comp_apply, distrib, distrib,
        Algebra.comp_apply, Algebra.comp_apply]
    rw [← act]
    apply laws.upper g h _ ha
    intro r s hrs hr
    rw [act]
    have hb : Additive (denote .b ⬝ (g ⬝ r ⬝ s)) := by
      intro x y
      apply Algebra.ext
      intro w
      rw [Algebra.b_apply, distrib, add r s hrs hr, distrib,
        Algebra.b_apply, Algebra.b_apply]
    exact laws.upper g _ _ hb fun t u htu _ =>
      (mul r s t u hrs htu).trans (laws.lower g _ _ (admissible_comp hrs htu))
  · simpa only [identity_comp] using comp_mono he (le_refl (a ⬝ g))

/-- Evaluation at a fixed argument is additive in the function position. -/
theorem Rules.atArg {a : D} (laws : Rules a) (f x z : D)
    (bound : ∀ r s, Admissible r s → Additive r → f ⬝ r ⬝ s ⬝ x ≤ z) :
    a ⬝ f ⬝ x ≤ z := by
  let ev := (denote .c : D) ⬝ denote .identity ⬝ x
  have he (y : D) : ev ⬝ y = y ⬝ x :=
    (Algebra.c_apply _ _ _).trans (congrArg (fun f => f ⬝ x) (Algebra.identity_apply _))
  have hj : Additive ev := by
    intro y w
    rw [he, he, he]
    exact OrderedAlgebra.sup_app _ _ _
  rw [← he]
  exact laws.upper f ev z hj fun r s hrs hr => (he _).le.trans (bound r s hrs hr)

/-- A Church numeral generator. The same pair wraps the initial value and
the step function. All variables here range over algebra elements. -/
def NumeralGenerator (g : D) : Prop :=
  ∀ r s m h x, g ⬝ r ⬝ s ⬝ m ⬝ h ⬝ x =
    r ⬝ (m ⬝ comp s (comp h r) ⬝ (s ⬝ x))

theorem numeral_closure {a g : D} (laws : Rules a) (gen : NumeralGenerator g) :
    denote .identity ≤ a ⬝ g ∧ comp (a ⬝ g) (a ⬝ g) = a ⬝ g := by
  have distrib (x y z : D) : (x ⊔ y) ⬝ z = x ⬝ z ⊔ y ⬝ z := OrderedAlgebra.sup_app _ _ _
  apply closure_of_generator laws
  · apply Algebra.le_of_app_le
    intro m
    apply Algebra.le_of_app_le
    intro h
    apply Algebra.le_of_app_le
    intro x
    rw [gen, identity_comp, comp_identity, Algebra.identity_apply, Algebra.identity_apply,
      Algebra.identity_apply]
  · intro r s _ hr m n
    apply Algebra.ext
    intro h
    apply Algebra.ext
    intro x
    rw [gen, distrib, distrib, hr, distrib, distrib, gen, gen]
  · intro r s t u _ _
    apply Algebra.le_of_app_le
    intro m
    rw [Algebra.comp_apply]
    apply Algebra.le_of_app_le
    intro h
    apply Algebra.le_of_app_le
    intro x
    rw [gen, gen, gen, Algebra.comp_apply, Algebra.comp_apply]
    simp only [Algebra.comp_assoc, le_refl]

/-- Deriving the successor typing rule leaves one membership assumption
on the unknown program m. The equation for n is the definition of successor. -/
theorem numeral_successor {a g m n : D} (laws : Rules a) (gen : NumeralGenerator g)
    (succ : ∀ h x, n ⬝ h ⬝ x = h ⬝ (m ⬝ h ⬝ x))
    (input : a ⬝ g ⬝ m = m) : a ⬝ g ⬝ n = n := by
  apply le_antisymm
  · apply laws.atArg
    intro r s hrs _
    apply Algebra.le_of_app_le
    intro h
    apply Algebra.le_of_app_le
    intro x
    have hi : g ⬝ r ⬝ s ⬝ m ≤ m :=
      (Algebra.app_mono (laws.lower g r s hrs) (le_refl m)).trans_eq input
    have hh := Algebra.app_mono (Algebra.app_mono hi (le_refl h)) (le_refl x)
    rw [gen] at hh
    rw [gen, succ, Algebra.comp_apply, Algebra.comp_apply, succ]
    exact ((admissible_iff r s).mp hrs _).trans (Algebra.app_mono le_rfl hh)
  · have hl := Algebra.app_mono (numeral_closure laws gen).1 (le_refl n)
    rwa [Algebra.identity_apply] at hl

end Abstract

open Observation.Behavior

/-- Soundness in the concrete observational quotient. -/
theorem sound : Rules aConstructor where
  lower f _ _ hrs := aBind_instance_le f [] hrs
  upper f h z ha bound := by
    apply PreservesJoin.app_le_of_trace_cover (g := h) ha
    · exact ⟨_, bound _ _ Algebra.admissible_identity identity_preservesJoin⟩
    · intro args hargs
      obtain ⟨r, s, hrs, hr, htr⟩ := Hereditary.exists_joinPair_of_trace f [] hargs
      exact ⟨_, htr, bound r s hrs hr⟩

theorem church_generator : NumeralGenerator (D := Behavior)
    (Algebra.denote ChurchNumeral.generator) := by
  intro r s m h x
  have e := Hereditary.generator_apply ChurchNumeral.typeCode r s
  exact (congrArg (fun u => app (app (app u m) h) x) e).trans
    (ChurchNumeral.transport_apply r s m h x)

/-- Concrete program with one residual input obligation. -/
theorem church_successor (m : Behavior) (hm : app ChurchNumeral.raw m = m) :
    app ChurchNumeral.raw (app (Algebra.denote ChurchNumeral.successor) m) =
      app (Algebra.denote ChurchNumeral.successor) m :=
  numeral_successor sound church_generator (m := m)
    (n := app (Algebra.denote ChurchNumeral.successor) m) (ChurchNumeral.successor_apply m) hm

end Hstar.EffectiveA
