module

public import Hstar.Oracle.WorkExtension

/-! # Interpreting signed Horn deductions in an arbitrary combinatory algebra
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Realize
open Hstar.Algebra
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

structure Reading (D : Type*) where
  unary : Tag → D → Prop
  order : D → D → Prop

variable (m : Reading D)

def accepts : Claim → Prop
  | .eq x y => v(x) = v(y)
  | .le x y => m.order v(x) v(y)
  | .nle x y => ¬ m.order v(x) v(y)
  | .yes k x => m.unary k v(x)
  | .no k x => ¬ m.unary k v(x)

theorem opposite {p q} (h : Opposite p q) : accepts m q ↔ ¬ accepts m p := by
  cases h <;> simp [accepts]

def Model (s : Bundle) :=
  ∀ c ∈ s, ∀ σ, (c σ).inputs.Forall (accepts m) → accepts m (c σ).output

theorem append {s t : Bundle} (a : Model m s) (b : Model m t) : Model m (s ++ t) :=
  fun c i => (List.mem_append.mp i).elim (a c) (b c)

theorem replay {s p} (h : Model m s) (d : Proves s p) : accepts m p := by
  induction d with
  | refl => rfl
  | symm _ a => exact Eq.symm a
  | trans _ _ a b => exact Eq.trans a b
  | ap _ _ a b => exact congrArg₂ Algebra.app a b
  | yes _ _ i j | no _ _ i j =>
    simp only [accepts] at *
    rwa [← j]
  | le _ _ _ i j k | nle _ _ _ i j k =>
    simp only [accepts] at *
    rwa [← j,← k]
  | fire i σ _ a => exact h _ i σ (List.forall_iff_forall_mem.mpr a)
  | contra i σ j k _ _ _ n a =>
    apply (opposite m j).mpr
    intro b
    apply (opposite m k).mp n (h _ i σ ?_)
    refine List.forall_iff_forall_mem.mpr fun x l => ?_
    exact (eq_or_ne x _).elim (fun e => e.symm ▸ b) (a x l)

theorem mixed {s : List Mixed.Rule} (h : Mixed.Algebraic.closed (m.unary .proof) s) :
    Model m (s.map raw) := by
  have e (p : Mixed.Fact) : accepts m (inject p) ↔ Mixed.Algebraic.holds (m.unary .proof) p :=
    by cases p <;> rfl
  intro c i σ j
  obtain ⟨k,u,rfl⟩ := List.mem_map.mp i
  apply (e _).mpr (h k u σ ?_)
  intro p w
  exact (e _).mp (List.forall_iff_forall_mem.mp j _ (List.mem_map_of_mem w))

end Realize

end Hstar.Observation.Completion.Reflection.Work
