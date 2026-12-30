module

public import Hstar.Oracle.LayerScan
import Hstar.Oracle.CompletedOrder

/-! # Exact recognition of generated data by one callback equation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {F : Family} {D : Set Completion} {u f k : Completion}

namespace Traverses
variable (h : Traverses F u) (g : Generates F f D)
include h g

theorem supported (k : Completion) : Supported D (scan u f k) := by
  apply Supported.fixed
  intro r d
  exact (supported_step (f := f) (k := k) (h.support d)).increase fun _ e => g.closed e

theorem argument (d : Decoded u f k) : ∀ x ∈ D, Domain (scan u f k) x := by
  apply g.least {x | Domain (scan u f k) x}
  rintro _ ⟨x,hx,rfl⟩
  have m : Domain (app u (scan u f k)) x :=
    h.keep (D := {y | Domain (scan u f k) y}) (fun _ a => a) x hx
  have e := reads_step (decoded_at d m) m
  rwa [show app (transform u f k) (scan u f k) = scan u f k from (fixed_at _).symm] at e

theorem decoded_iff : Decoded u f k ↔ ∀ x ∈ F D, app k (app f x) = x := by
  refine ⟨fun d x a => decoded_at d (h.keep (h.argument g d) x a),fun d => ?_⟩
  have m := h.support (h.supported g k)
  apply le_antisymm <;> apply m <;> intro x hx <;> rw [comp_apply,identity_apply,d x hx]

theorem selectable (r : Regular F) (d : Decoded u f k) : Selectable D :=
  ((roundTrip_iff g r (boxes_enumerates _)).mpr ((h.decoded_iff g).mp d)).selectable
    g r (boxes_enumerates _)

theorem recognizes (r : Regular F) (d : Decoded u f k) (x : Completion) :
    Domain (scan u f k) x ↔ x ∈ D :=
  domain_exact (h.selectable g r d) (h.supported g k) (h.argument g d)

theorem order (d : Decoded u f k) : Guards D (scan u f k) :=
  fun _ _ => ⟨fun a x e => (h.argument g d x e).atPoint a,h.supported g k _ _⟩

theorem operator (r : Regular F) (d : Decoded u f k) (x : Completion) :
    Domain (app u (scan u f k)) x ↔ x ∈ F D := by
  have q := selectable_iff_exposed.mp (h.selectable g r d)
  have a := selectable_iff_exposed.mpr ((r.mono q).trans (r.lift D))
  exact domain_exact a (h.support (h.supported g k)) (h.keep (h.argument g d))

end Traverses

end Generation.Layer

end Hstar.Observation.Completion
