module

public import Hstar.Oracle.AuditLocalBasis
import Hstar.Oracle.AuditLocalLift
public import Hstar.Oracle.AuditLocal

/-! # Closed derivations are equivalent to derivations with fresh probes

Congruence, substitution, constants and six pairs of closed programs
suffice for every closed conclusion of the audit. The two absorption
rules are included among the pairs.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit.Basis
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app

inductive Derives : Term → Term → Prop where
  | refl (x) : Derives x x
  | symm {x y} : Derives x y → Derives y x
  | trans {x y z} : Derives x y → Derives y z → Derives x z
  | ap {f g x y} : Derives f g → Derives x y → Derives (f ▹ x) (g ▹ y)
  | subst (f g x) : Derives (Term.s ▹ f ▹ g ▹ x) (f ▹ x ▹ (g ▹ x))
  | const (x y) : Derives (Term.k ▹ x ▹ y) x
  | given (i) : Derives (law i).1 (law i).2

theorem Derives.sound {D : Type*} [CombinatoryAlgebra D] (h : Valid D)
    {x y} (d : Derives x y) : (Algebra.denote x : D) = Algebra.denote y := by
  induction d with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j
  | subst => exact Algebra.s_apply _ _ _
  | const => exact Algebra.k_apply _ _
  | given => exact h _

def congruence : Setoid Term :=
  ⟨Derives,Derives.refl,fun h => h.symm,fun h i => h.trans i⟩

abbrev Program := Quotient congruence
def code (t : Term) : Program := Quotient.mk congruence t

theorem code_eq (x y : Term) : code x = code y ↔ Derives x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ congruence x y h⟩

instance : CombinatoryAlgebra Program where
  app x y := Quotient.liftOn₂ x y (fun f t => code (f ▹ t))
    (fun _ _ _ _ h k => (code_eq _ _).mpr (.ap h k))
  s := code .s
  k := code .k
  j := code .j
  app_s x y z := Quotient.inductionOn₃ x y z fun f g t =>
    (code_eq _ _).mpr (.subst f g t)
  app_k x y := Quotient.inductionOn₂ x y fun u v =>
    (code_eq _ _).mpr (.const u v)

theorem denote_eq (x : Term) : (Algebra.denote x : Program) = code x := by
  induction x with
  | s | k | j => rfl
  | app f x i j =>
    change (Algebra.denote f : Program) ⬝ Algebra.denote x = _
    rw [i,j]
    rfl

theorem valid : Valid Program := by
  intro i
  rw [denote_eq,denote_eq]
  exact (code_eq _ _).mpr (.given i)

/-- This equivalence holds for all finite programs, independently of
the data presentation and of the arithmetic translation. -/
theorem exact_iff (x y : Term) : Derives x y ↔ Closed x y := by
  refine ⟨fun h => (closed_iff ..).mpr (h.sound open_valid),fun h => ?_⟩
  have e : (Algebra.denote x : Program) = Algebra.denote y :=
    sound valid h (fun _ => code .k)
  rw [denote_eq,denote_eq] at e
  exact (code_eq _ _).mp e

/-- Conversion in the audited guarded quotient has a presentation
using only closed program equations. -/
theorem tags_exact_iff {a : Finite.Alphabet} (seed : Derives (a.k ▹ a.z) .k)
    (x y : Term) :
    Finite.Converts (LocalData.tags (withAudit a)) x y ↔ Derives x y :=
  (tags_exact ((exact_iff ..).mp seed) x y).trans (exact_iff x y).symm

end Hstar.Observation.Completion.Reflection.Audit.Basis
