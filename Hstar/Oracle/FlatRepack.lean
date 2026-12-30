module

public import Hstar.Oracle.FlatModel
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.HornFamilies

/-! # Why the rejection rule repacks the environment

A body can decode on every pair while failing to decode at the
least element. Thus a valid rejection need not have a globally
well-formed body.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Flat
open Shallow.Basis (concrete)
open Cut.Sections (const_inj const_ne_pair)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "K" => embed (Algebra.denote Term.k)

theorem Decodes.ne_bot {v : Completion} {P : Prop} (h : Decodes v P) : v ≠ BOT := by
  have k : BOT = app K BOT := by
    apply ext_app
    intro x
    rw [bot_apply,k_apply]
  induction h with
  | atom => exact fun e => const_ne_pair _ _ _ (k.symm.trans (const_inj (e.trans k)).symm)
  | meet => exact fun e => const_ne_pair _ _ _ (k.symm.trans e.symm)
  | reject _ i =>
    intro e
    have r := const_inj ((const_inj (e.trans k)).trans k)
    exact i BOT (by rw [r,bot_apply])

theorem pack_required :
    ∃ q, Seq (concrete.atom I I) (concrete.all q) ∧ ¬ Form q := by
  let v := app K (pair BOT TOP)
  let q := app (app C I) (app K (app K v))
  have atPair (x e : Completion) : Decodes (app q (pair x e)) (BOT = TOP) := by
    dsimp only [q]
    rw [tran_apply,identity_apply,Horn.pair_at,k_apply,k_apply]
    exact .atom _ _
  refine ⟨q,⟨Form.atom _ _,form_all_iff.mpr (fun x e => ⟨_,atPair x e⟩),?_⟩,?_⟩
  · intro e _
    exact holds_all_iff.mpr fun x => ⟨_,atPair x e,
      fun h => Behavior.bot_ne_top (embedding.injective h)⟩
  intro h
  obtain ⟨_,d⟩ := h BOT
  apply d.ne_bot
  change app (app (app C I) _) BOT = BOT
  rw [tran_apply,identity_apply,bot_apply]

theorem without_pack :
    ∃ p q, Seq p (concrete.all q) ∧
      ¬ Seq (concrete.push (concrete.dot p concrete.tl) q)
        (concrete.atom (app K BOT) (app K TOP)) := by
  obtain ⟨q,i,j⟩ := pack_required
  exact ⟨_,q,i,fun d => j (form_push_iff.mp d.1).2⟩

end Hstar.Observation.Completion.Reflection.Flat
