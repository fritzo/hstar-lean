module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.RelabelCode
import Hstar.Oracle.RelabelTwo

/-! # Scott order prevents a natural packing of two independent observations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

/-- The input positions can be relabeled independently of the program
argument. The output relabeling here is ordinary postcomposition. -/
def Packs (F : (ι → Completion) → Completion) :=
  ∀ z, Commutes (fun x => F x •ₐ z) push ∧ Commutes (fun x => F x •ₐ z) dispatch

theorem collapses {e : ι → Completion} (inj : Function.Injective e) (k : Packs F) :
    ∃ i, ∀ x, F x = K •ₐ x i := by
  obtain ⟨i,r⟩ := (two inj).mp (k BOT)
  refine ⟨i,fun x => ext_app ?_⟩
  intro z
  obtain ⟨j,s⟩ := (two inj).mp (k z)
  have same : i = j := by
    classical
    by_contra h
    let y := fun t => if i = t then TOP else BOT
    have p := app_mono (le_refl (F y)) (embed_bot_le z)
    rw [r y,s y] at p
    simp only [y,ite_true,h,ite_false] at p
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) p))
  rw [s x,same,k_apply]

theorem no_pair {G : Completion → Completion → Completion}
    (inj : Function.Injective (Function.uncurry G)) :
    ¬ Packs (fun f : Bool → Completion => G (f true) (f false)) := by
  let e : Bool → Completion := fun b => if b then TOP else BOT
  have d : BOT ≠ TOP := fun j => Behavior.bot_ne_top (embedding.injective j)
  have j : Function.Injective e := by
    intro i k
    cases i <;> cases k <;> simp [e,d,d.symm]
  intro k
  obtain ⟨i,h⟩ := collapses j k
  have eq := (h e).trans (h (fun _ => e i)).symm
  have v : (e true,e false) = (e i,e i) := inj eq
  exact Bool.false_ne_true (j (congrArg Prod.snd v |>.trans (congrArg Prod.fst v).symm))

end Hstar.Observation.Completion.Relabel
