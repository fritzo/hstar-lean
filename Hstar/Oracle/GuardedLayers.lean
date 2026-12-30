module

public import Hstar.Oracle.ExposedPoints
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # One guard equation on the inputs to an inductive datatype
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer

/-- The parameter is a family of constructor arguments, indexed by
the carrier available for recursive occurrences. -/
abbrev Family := Set Completion → Set Completion

structure Regular (F : Family) : Prop where
  mono : Monotone F
  lift : ∀ D, F (exposed D) ⊆ exposed (F D)

/-- Leastness is among all sets of completed programs. -/
structure Generates (F : Family) (f : Completion) (D : Set Completion) : Prop where
  closed : app f '' F D ⊆ D
  least : ∀ X, app f '' F X ⊆ X → D ⊆ X

variable {F : Family} {D : Set Completion} {e f k : Completion}

theorem Generates.unfold (g : Generates F f D) (r : Regular F) :
    app f '' F D = D :=
  Set.Subset.antisymm g.closed (g.least _ (Set.image_mono (r.mono g.closed)))

theorem RoundTrip.selectable (h : RoundTrip e f k) (g : Generates F f D)
    (r : Regular F) (he : Enumerates (F D) e) : Selectable D := by
  apply selectable_iff_exposed.mpr
  apply g.least
  rintro _ ⟨x,hx,rfl⟩
  rw [← g.unfold r]
  exact h.transfer he (r.lift _ hx)

theorem RoundTrip.unpack (h : RoundTrip e f k) (g : Generates F f D)
    (r : Regular F) (he : Enumerates (F D) e) (x : Completion) (hx : x ∈ F D) :
    app k (app f x) = x :=
  h.atPoint he (r.lift D (r.mono (selectable_iff_exposed.mp (h.selectable g r he)) hx))

theorem roundTrip_iff (g : Generates F f D) (r : Regular F) (he : Enumerates (F D) e) :
    RoundTrip e f k ↔ ∀ x ∈ F D, app k (app f x) = x := by
  refine ⟨fun h => h.unpack g r he,fun a => ?_⟩
  apply ext_app
  intro p
  rw [guard_apply,guard_apply,he _,he _]
  apply iSup_congr
  intro x
  rw [subs_apply,subs_apply,comp_apply,a _ x.property,identity_apply]

theorem RoundTrip.injective (h : RoundTrip e f k) (g : Generates F f D)
    (r : Regular F) (he : Enumerates (F D) e) : Set.InjOn (app f) (F D) := by
  intro x hx y hy eq
  rw [← h.unpack g r he x hx,eq,h.unpack g r he y hy]

theorem RoundTrip.repack (h : RoundTrip e f k) (g : Generates F f D)
    (r : Regular F) (he : Enumerates (F D) e) (x : Completion) (hx : x ∈ D) :
    app k x ∈ F D ∧ app f (app k x) = x := by
  rw [← g.unfold r] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [h.unpack g r he _ hy]
  exact ⟨hy,rfl⟩

end Hstar.Observation.Completion.Generation.Layer
