module

public import Hstar.Oracle.FamilyScheme
public import Hstar.Oracle.WorkConservation
import Hstar.Oracle.ObserverCompiler

/-! # Eliminating both directions of a native family comparison shortcut -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}
open Signed

def goal (g a : Ty) (f h : Term) :=
  (Ty.paired.both g).sub (a.pull (outputs f h))

theorem link (j : Term → Term → Claim) (l r : Term → Term → Term)
    (k : ∀ w, s ⊆ w → ∀ f h, Proves w (j f h) ↔ Proves w (.eq (l f h) (r f h))) :
    Conservative s (Work.both j (fun f h => .eq (l f h) (r f h))) := by
  apply iff_local.mpr
  intro c m σ x z dir
  rcases List.mem_cons.mp m with rfl|m
  · cases dir with
    | forward => exact (k _ (fun _ i => List.mem_append_left _ i) _ _).mp (given _ (.head _))
    | reverse _ h => cases h
  obtain rfl := List.mem_singleton.mp m
  cases dir with
  | forward => exact (k _ (fun _ i => List.mem_append_left _ i) _ _).mpr (given _ (.head _))
  | reverse j _ m =>
    obtain rfl := List.mem_singleton.mp m
    cases j

def Scheme.bridge (x : Scheme) (p : Inputs) :=
  Work.both (goal p.context x.denote) fun f h =>
    .eq (run p f h (x.side false)) (run p f h (x.side true))

theorem Scheme.conservative (d : core b ⊆ s) (j : wiring ⊆ s) (e : fact extensional ∈ s)
    {x : Scheme} (r : Ready s x) (p : Inputs) (k : Gated s p.gate) :
    Conservative s (x.bridge p) := by
  apply link
  intro w i f h
  exact native (b := b) (fun _ z => i (d z)) (i e) (fun _ z => i (j z)) (r.lift i) p (fun m => k (m.shrink i)) f h

end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
