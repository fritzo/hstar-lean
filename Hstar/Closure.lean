module

public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints

/-!
# The corrected closure construction on a complete lattice

For a monotone map f, saturate f x = μy. x ⊔ f y. This constructs the least
closure operator above f, without assuming that f preserves binary joins.
The induced operator on monotone maps is itself a closure operator, and
closing a pointwise join gives the type intersection operation.

These are order-theoretic results. Identifying these operations with finite
SKJ terms in the intended H* semantics remains a separate obligation.
-/

@[expose] public section

namespace Hstar
namespace Closure

variable {D : Type*} [CompleteLattice D]

/-- The least f-prefixed point above x. -/
def saturate (f : D →o D) (x : D) : D :=
  (OrderHom.const D x ⊔ f).lfp

theorem saturate_unfold (f : D →o D) (x : D) :
    saturate f x = x ⊔ f (saturate f x) :=
  (OrderHom.const D x ⊔ f).map_lfp.symm

theorem le_saturate (f : D →o D) (x : D) : x ≤ saturate f x := by
  rw [saturate_unfold f x]
  exact le_sup_left

theorem map_saturate_le (f : D →o D) (x : D) :
    f (saturate f x) ≤ saturate f x :=
  le_sup_right.trans (saturate_unfold f x).symm.le

/-- Leastness uses a prefixed point, rather than any join-preservation law. -/
theorem saturate_le (f : D →o D) {x y : D} (hxy : x ≤ y) (hy : f y ≤ y) :
    saturate f x ≤ y :=
  (OrderHom.const D x ⊔ f).lfp_le (sup_le hxy hy)

theorem saturate_eq_iff (f : D →o D) (x : D) :
    saturate f x = x ↔ f x ≤ x := by
  constructor
  · intro h
    simpa only [h] using map_saturate_le f x
  · intro h
    exact (saturate_le f le_rfl h).antisymm (le_saturate f x)

/-- With Scott continuity, saturation is witnessed by finite unfoldings. -/
theorem saturate_eq_iSup_iterate (f : D →o D) (hf : ScottContinuous f) (x : D) :
    saturate f x = ⨆ n : Nat, (fun y => x ⊔ f y)^[n] ⊥ := by
  apply fixedPoints.lfp_eq_sSup_iterate
  exact (((ScottContinuous.const x).prodMk hf).comp ScottContinuous.sup₂).ωScottContinuous

/-- Saturation packages as Mathlib's standard closure operator. -/
def generated (f : D →o D) : ClosureOperator D :=
  ClosureOperator.ofPred (saturate f) (fun x => f x ≤ x)
    (le_saturate f) (map_saturate_le f) (fun {_ _} => saturate_le f)

theorem le_generated (f : D →o D) : f ≤ (generated f).toOrderHom :=
  fun x => (f.mono (le_saturate f x)).trans (map_saturate_le f x)

theorem generated_mono {f g : D →o D} (h : f ≤ g) :
    (generated f).toOrderHom ≤ (generated g).toOrderHom :=
  fun x => saturate_le f (le_saturate g x)
    ((h (saturate g x)).trans (map_saturate_le g x))

/-- Every closure above f is above its generated closure. -/
theorem generated_le (f : D →o D) (c : ClosureOperator D) (h : f ≤ c.toOrderHom) :
    (generated f).toOrderHom ≤ c.toOrderHom := by
  intro x
  apply saturate_le f (c.le_closure x)
  exact (h (c x)).trans (c.idempotent x).le

theorem generated_of_closure (c : ClosureOperator D) :
    generated c.toOrderHom = c := by
  apply ClosureOperator.ext
  intro x
  exact (generated_le c.toOrderHom c le_rfl x).antisymm (le_generated c.toOrderHom x)

/-- The operation taking a monotone map to its least dominating closure. -/
def universal : ClosureOperator (D →o D) where
  toFun f := (generated f).toOrderHom
  monotone' _ _ h := generated_mono h
  le_closure' := le_generated
  idempotent' f := congrArg ClosureOperator.toOrderHom (generated_of_closure (generated f))

/-- The correctly oriented recursion g ↦ I ⊔ f ∘ g. -/
def step (f : D →o D) : (D →o D) →o (D →o D) where
  toFun g := OrderHom.id ⊔ f.comp g
  monotone' _ _ h := sup_le_sup le_rfl (fun x => f.mono (h x))

/-- Pointwise saturation agrees with the corrected function-space fixed point. -/
theorem universal_eq_lfp (f : D →o D) : universal f = (step f).lfp := by
  apply le_antisymm
  · intro x
    have h : x ⊔ f ((step f).lfp x) ≤ (step f).lfp x :=
      (congrArg (fun g : D →o D => g x) (step f).map_lfp).le
    exact saturate_le f (le_sup_left.trans h) (le_sup_right.trans h)
  · apply (step f).lfp_le
    intro x
    exact (saturate_unfold f x).symm.le

/-- Type intersection is closure of the pointwise join. -/
def intersection (f g : D →o D) : D →o D := universal (f ⊔ g)

theorem intersection_eq_iff (f g : D →o D) (x : D) :
    intersection f g x = x ↔ f x ≤ x ∧ g x ≤ x := by
  change saturate (f ⊔ g) x = x ↔ _
  rw [saturate_eq_iff]
  exact sup_le_iff

/-- For closures, the inhabitants of the intersection are exactly the common fixed points. -/
theorem intersection_closures_eq_iff (c d : ClosureOperator D) (x : D) :
    intersection c.toOrderHom d.toOrderHom x = x ↔ c x = x ∧ d x = x := by
  rw [intersection_eq_iff]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨hc.antisymm (c.le_closure x), hd.antisymm (d.le_closure x)⟩
  · rintro ⟨hc, hd⟩
    exact ⟨hc.le, hd.le⟩

theorem intersection_comm (f g : D →o D) : intersection f g = intersection g f := by
  simp only [intersection, sup_comm]

theorem intersection_self (f : D →o D) : intersection f f = universal f := by
  simp only [intersection, sup_idem]

theorem intersection_assoc (f g h : D →o D) :
    intersection (intersection f g) h = intersection f (intersection g h) := by
  simp only [intersection, universal.closure_sup_closure_left,
    universal.closure_sup_closure_right, sup_assoc]

end Closure
end Hstar
