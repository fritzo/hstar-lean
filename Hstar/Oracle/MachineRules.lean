module

import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.DetectorElimination
public import Hstar.Oracle.ObserverCompiler
public import Hstar.Oracle.TraceNaturality
import Hstar.Oracle.MachineInduction

/-! # Signed induction rules indexed by a transition program -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open TraceTest (machine)
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool} {d e r f g x y : A}
local infixl:70 " ▹ " => Term.app
local notation "C" => Term.c
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)

open Work.Signed

/-- Fixing the source transition leaves two variables. Taking `src σ = σ 2`
gives the generic three-variable versions. -/
def laws (src : (ℕ → Term) → Term) : Bundle := [
  fun σ => ⟨[.eq ((B ▹ σ 0) ◆ src σ) ((L ▹ σ 0) ◆ σ 1)],
    .eq ((machine ▹ src σ) ◆ (L ▹ σ 0)) ((L ▹ σ 0) ◆ (machine ▹ σ 1))⟩,
  fun σ => ⟨[.le ((B ▹ σ 0) ◆ src σ) ((L ▹ σ 0) ◆ σ 1)],
    .le ((machine ▹ src σ) ◆ (L ▹ σ 0)) ((L ▹ σ 0) ◆ (machine ▹ σ 1))⟩,
  fun σ => ⟨[.le ((L ▹ σ 0) ◆ σ 1) ((B ▹ σ 0) ◆ src σ)],
    .le ((L ▹ σ 0) ◆ (machine ▹ σ 1)) ((machine ▹ src σ) ◆ (L ▹ σ 0))⟩]

theorem eliminate (u : Detector.Supports b s) (src : (ℕ → Term) → Term) :
    Conservative s (laws src) := by
  apply Detector.compile u
  · intro c k σ
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;> simp [Native.Fragment,Native.Supported]
  intro A _ o m h i c k σ
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl <;>
    simp only [NativeLaw.SoundIn,List.forall_iff_forall_mem,List.mem_singleton,forall_eq,
      Detector.eq,m.le,m.comp,m.invoke L,m.invoke B,m.invoke machine]
  · exact natural m u.core h i
  · exact covariant m u.core h i
  exact contravariant m u.core h i

theorem valid (src : (ℕ → Term) → Term) : Certified (laws src) :=
  (eliminate (Detector.supports false) src).certified (Detector.sound _)

def forSource (t : Term) := laws fun _ => t

theorem use_law {u v w : Term} (h : forSource u ⊆ s)
    (k : Proves s (.eq ((B ▹ w) ◆ u) ((L ▹ w) ◆ v))) :
    Proves s (.eq ((machine ▹ u) ◆ (L ▹ w)) ((L ▹ w) ◆ (machine ▹ v))) := by
  apply Proves.fire (h (.head _)) (fun | 0 => w | _ => v)
  intro p z
  exact (List.mem_singleton.mp z).symm ▸ k

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
