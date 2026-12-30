module

public import Hstar.Oracle.WorkFacts
import Hstar.Oracle.FoldPairModel

/-! # Extensions by arbitrary families of certified signed clauses
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open DataTerms (value)
open Power (Ctx Env)

structure Rule where
  inputs : List Claim
  output : Claim

def Rule.Sound (r : Rule) := r.inputs.Forall Claim.True → r.output.True

abbrev Family := (ℕ → Term) → Rule
abbrev Bundle := List Family

def two (f : Term → Term → Rule) : Family := fun σ => f (σ 0) (σ 1)
def one (f : Term → Rule) : Family := fun σ => f (σ 0)
def ground (r : Rule) : Family := fun _ => r

def Certified (s : Bundle) := ∀ c ∈ s, ∀ σ, (c σ).Sound
theorem Certified.append {s t : Bundle} (i : Certified s) (j : Certified t) :
    Certified (s ++ t) := fun c h => (List.mem_append.mp h).elim (i c) (j c)

theorem Certified.sub {s t : Bundle} (i : Certified s) (j : t ⊆ s) :
    Certified t := fun c h => i c (j h)

def raw (c : Mixed.Rule) : Family := fun σ =>
  ⟨c.inputs.map (fun p => inject (Mixed.instanceAt σ p)),inject (Mixed.instanceAt σ c.output)⟩

def core (b : Bool) := (FoldPair.vanish b).map raw

theorem core_certified (b : Bool) : Certified (core b) := by
  intro c m σ h
  obtain ⟨k,j,rfl⟩ := List.mem_map.mp m
  apply (inject_true _).mpr (reference b _ j σ ?_)
  intro p hp
  exact (inject_true _).mp (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem hp))

inductive Opposite : Claim → Claim → Prop where
  | le {x y} : Opposite (.le x y) (.nle x y)
  | nle {x y} : Opposite (.nle x y) (.le x y)
  | yes {k x} : Opposite (.yes k x) (.no k x)
  | no {k x} : Opposite (.no k x) (.yes k x)

theorem Opposite.iff {p q} (i : Opposite p q) : q.True ↔ ¬ p.True := by
  cases i <;> simp [Claim.True]

/-- All clauses can consume conclusions obtained by any previous inference.
A negative fact requires evidence, including in a contrapositive step. -/
inductive Proves (s : Bundle) : Claim → Prop where
  | refl (x) : Proves s (.eq x x)
  | symm {x y} : Proves s (.eq x y) → Proves s (.eq y x)
  | trans {x y z} : Proves s (.eq x y) → Proves s (.eq y z) → Proves s (.eq x z)
  | ap {f g x y} : Proves s (.eq f g) → Proves s (.eq x y) →
      Proves s (.eq (.app f x) (.app g y))
  | yes {x y k} : Proves s (.yes k x) → Proves s (.eq x y) → Proves s (.yes k y)
  | no {x y k} : Proves s (.no k x) → Proves s (.eq x y) → Proves s (.no k y)
  | le {x y u v} : Proves s (.le x y) → Proves s (.eq x u) → Proves s (.eq y v) →
      Proves s (.le u v)
  | nle {x y u v} : Proves s (.nle x y) → Proves s (.eq x u) → Proves s (.eq y v) →
      Proves s (.nle u v)
  | fire {c} : c ∈ s → ∀ σ, (∀ p ∈ (c σ).inputs, Proves s p) → Proves s (c σ).output
  | contra {c} : c ∈ s → ∀ σ, ∀ {p q u}, Opposite p q → Opposite (c σ).output u →
      p ∈ (c σ).inputs → Proves s u → (∀ a ∈ (c σ).inputs, a ≠ p → Proves s a) → Proves s q

variable {s : Bundle} {p : Claim}

theorem Proves.sound (i : Certified s) (d : Proves s p) : p.True := by
  induction d with
  | refl => rfl
  | symm _ h => exact Eq.symm h
  | trans _ _ h j => exact Eq.trans h j
  | ap _ _ h j =>
    simp only [Claim.True,DataTerms.value_app]
    exact congrArg₂ app h j
  | yes _ _ h j | no _ _ h j =>
    simp only [Claim.True] at *
    rwa [← j]
  | le _ _ _ h j k | nle _ _ _ h j k =>
    simp only [Claim.True] at *
    rwa [← j,← k]
  | fire m σ _ h => exact i _ m σ (List.forall_iff_forall_mem.mpr h)
  | contra m σ j k _ _ _ n h =>
    apply j.iff.mpr
    intro a
    apply k.iff.mp n (i _ m σ ?_)
    refine List.forall_iff_forall_mem.mpr fun x l => ?_
    exact (eq_or_ne x _).elim (fun e => e.symm ▸ a) (h x l)

theorem embed {b : Bool} (i : core b ⊆ s) {f : Mixed.Fact}
    (d : Mixed.Derives (FoldPair.vanish b) f) : Proves s (inject f) := by
  induction d with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h j => exact .trans h j
  | ap _ _ h j => exact .ap h j
  | convert _ _ h j => exact .yes h j
  | @fire c m σ _ h =>
    apply Proves.fire (c := raw c) (i (List.mem_map_of_mem m)) σ
    intro p l
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp l
    exact h a j

def target {Γ : Ctx} (p : Power.Source.Formula Γ) :=
  Claim.yes .proof (Annihilator.Literal.target Delta.alphabet p.encode)

theorem arithmetic {b : Bool} (i : core b ⊆ s) (m : Certified s) {Γ : Ctx}
    (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves s (target q)) ∧
    (Proves s (target q) → ∀ ρ : Env Γ, q.trueAt ρ) :=
  ⟨fun j => embed i ((FoldPair.vanish_arithmetic b q).1 j),
    fun j => (Annihilator.Feedback.exactly q).mp (j.sound m)⟩

theorem extend (b : Bool) (m : Certified s) {Γ : Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves (core b ++ s) (target q)) ∧
    (Proves (core b ++ s) (target q) → ∀ ρ : Env Γ, q.trueAt ρ) :=
  arithmetic (b := b) (fun _ h => List.mem_append_left _ h) ((core_certified b).append m) q

end Hstar.Observation.Completion.Reflection.Work
