module

public import Hstar.Oracle.Sampling
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A join closure compares pointwise exactly for two-valued masks
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

namespace Samples

variable {h p x : Completion}

theorem join_reads : Reads (app J h) p x ↔ app h x = BOT ∧ p = x := by
  rw [reads_iff]
  simp only [j_apply,sup_app]
  constructor
  · intro u
    have b := u BOT
    rw [bot_apply,bot_apply,sup_eq_left.mpr (embed_bot_le _)] at b
    have e := u I
    rw [b,sup_eq_right.mpr (embed_bot_le _),identity_apply,identity_apply] at e
    exact ⟨e ▸ b,e⟩
  rintro ⟨u,rfl⟩ f
  rw [u,sup_eq_right.mpr (embed_bot_le _)]

theorem join_exact : Exact (app J h) ↔ comp DIV h = h := by
  constructor
  · intro d
    have eq : app (app J h) (comp DIV h) = app (app J h) h := by
      apply (d.compare ..).mpr
      intro x p u
      rw [comp_apply,(join_reads.mp u).1,app_embed,Behavior.div_bot]
    rw [j_apply,j_apply,sup_idem] at eq
    exact le_antisymm (sup_eq_left.mp eq)
      ((Kernel.consequence h h).mpr fun _ => id)
  intro d
  apply of_compare
  intro f g e
  rw [j_apply,j_apply]
  apply le_of_app_le
  intro x
  rw [sup_app,sup_app]
  by_cases hx : app h x = BOT
  · exact sup_le_sup le_rfl (e _ ⟨x,join_reads.mpr ⟨hx,rfl⟩⟩)
  have t : app h x = TOP := (congrArg (fun y => app y x) d.symm).trans
    ((comp_apply ..).trans (Kernel.nonzero hx))
  rw [t]
  exact (le_embed_top _).trans le_sup_left

theorem mask (f : Completion) : Exact (app J (comp DIV f)) := by
  apply join_exact.mpr
  apply le_antisymm
  · apply (Kernel.consequence ..).mpr
    intro x u
    rw [comp_apply,comp_apply,u,app_embed,Behavior.div_bot,app_embed,Behavior.div_bot]
  exact (Kernel.consequence ..).mpr fun _ => id

theorem join_identity : ¬ Exact (app J I) := by
  intro d
  have e := congrArg (fun u => app u I) (join_exact.mp d)
  change app (comp DIV I) I = app I I at e
  have u : I ≠ BOT := fun eq => Plotkin.idB_ne_bot (embedding.injective eq)
  rw [comp_apply,identity_apply,Kernel.nonzero u] at e
  have b := congrArg (fun f => app f BOT) e
  change app TOP BOT = app I BOT at b
  rw [identity_apply,top_apply] at b
  exact Behavior.bot_ne_top (embedding.injective b.symm)

end Samples

end Hstar.Observation.Completion
