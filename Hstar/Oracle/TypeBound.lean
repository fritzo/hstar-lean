module

public import Hstar.Oracle.EquationReflection
public import Hstar.Oracle.TypeSource
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RelationLimits

/-! # Order bounds as types

A bound describes membership by comparison of two program outputs.
Dependent products from partial images to bounds cost a single comparison.
Using a bound as input instead costs one absence-of-roots judgment.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at pair_eq)

/-- An ordered pair of programs. Neither is required to be a test. -/
structure Bound where
  lower : Completion
  upper : Completion

namespace Bound

def Has (D : Bound) (x : Completion) := D.lower ⋅ x ≤ D.upper ⋅ x

def equate (p q : Completion) : Bound := ⟨push p q,push q p⟩
def success (p : Completion) := equate p (K ⋅ I)
def fixed (p : Completion) := equate p I
def pre (p : Completion) : Bound := ⟨p,I⟩
def post (p : Completion) : Bound := ⟨I,p⟩

theorem equate_iff (p q x : Completion) : (equate p q).Has x ↔ p ⋅ x = q ⋅ x := by
  simp only [Has,equate,push_at]
  constructor
  · intro h
    have a := app_mono (le_refl hd) h
    have b := app_mono (le_refl tl) h
    rw [hd_pair,hd_pair] at a
    rw [tl_pair,tl_pair] at b
    exact le_antisymm a b
  intro h
  rw [h]

theorem success_iff (p x : Completion) : (success p).Has x ↔ Pass p x := by
  rw [success,equate_iff,k_apply]
  rfl

theorem fixed_iff (p x : Completion) : (fixed p).Has x ↔ p ⋅ x = x := by
  rw [fixed,equate_iff,identity_apply]

theorem pre_iff (p x : Completion) : (pre p).Has x ↔ p ⋅ x ≤ x := by
  rw [Has,pre,identity_apply]

theorem post_iff (p x : Completion) : (post p).Has x ↔ x ≤ p ⋅ x := by
  rw [Has,post,identity_apply]

variable (D : Bound)

def pull (f : Completion) : Bound := ⟨D.lower ◆ f,D.upper ◆ f⟩

theorem pull_iff (f x : Completion) : (D.pull f).Has x ↔ D.Has (f ⋅ x) := by
  simp only [Has,pull,comp_apply]

/-- Interpret a family by supplying its index to both programs. -/
def atIndex (x : Completion) : Bound := ⟨D.lower ⋅ x,D.upper ⋅ x⟩

/-- Dependent function type with parameter space supplied by a partial image. -/
def sections (A : Source) : Bound :=
  ⟨A.observe ◆ (S ⋅ D.lower),A.observe ◆ (S ⋅ D.upper)⟩

theorem sections_iff (A : Source) (f : Completion) :
    (D.sections A).Has f ↔ ∀ x, A.Has x → (D.atIndex x).Has (f ⋅ x) := by
  rw [Has,sections,comp_apply,comp_apply,A.le_iff]
  simp only [subs_apply,Has,atIndex]

/-- A bound in the domain already permits a more general implication. -/
def challenge (A : Bound) (f : Completion) :=
  Reflection.counterexample A.lower A.upper (keep D.lower f) (keep D.upper f)

theorem challenge_iff (A : Bound) (f : Completion) :
    Reflection.NoRoot (D.challenge A f) ↔ ∀ x, A.Has x → (D.atIndex x).Has (f ⋅ x) := by
  simp only [challenge,← Reflection.entails_iff,Reflection.Entails,Has,atIndex,keep_apply]

theorem directed {ι : Type} [Nonempty ι] {x : ι → Completion}
    (d : Directed (· ≤ ·) x) (h : ∀ i, D.Has (x i)) : D.Has (⨆ i, x i) := by
  rw [Has,app_directed _ d,app_directed _ d]
  exact iSup_mono h

end Bound
end Dependent
end Hstar.Observation.Completion
