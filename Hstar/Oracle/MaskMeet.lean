module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.SamplingNucleus
public import Hstar.A.CompletedPairs
public import Hstar.Oracle.SamplingDeflation
import Hstar.Oracle.SamplingAxes

/-! # Composition and application in the interval below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Samples

namespace Deflation

variable {x y z : Completion}

theorem prod_le_id (d : x ≤ I) (e : y ≤ I) : comp x y ≤ I :=
  (product_le e).trans d

theorem commute_comp (d : x ≤ I) (e : y ≤ I) : comp x y = comp y x :=
  le_antisymm ((meet e d).mpr ⟨product_le_right d,product_le e⟩)
    ((meet d e).mpr ⟨product_le_right e,product_le d⟩)

theorem comp_join (x y z : Completion) : comp (x ⊔ y) z = comp x z ⊔ comp y z := by
  apply ext_app
  intro t
  simp only [comp_apply,sup_app]

theorem comp_all {ι : Type} (f : ι → Completion) (x : Completion) :
    comp (⨆ i, f i) x = ⨆ i, comp (f i) x := by
  apply ext_app
  intro t
  simp only [comp_apply,iSup_app_left]

theorem assoc (x y z : Completion) : comp (comp x y) z = comp x (comp y z) := by
  apply ext_app
  intro t
  simp only [comp_apply]

theorem live_at_top (d : x ≤ I) (h : x ≠ BOT) : app x TOP = TOP := by
  obtain ⟨⟨⟨a,b⟩,e,u⟩⟩ := nonempty d h
  refine le_antisymm (le_embed_top _) ?_
  apply le_of_app_le
  intro z
  have k : piece (.arrow a b) ≤ x := u
  have m := app_mono (app_mono k (le_refl TOP)) (le_refl z)
  rw [arrow,top_apply,live b e] at m
  rwa [top_apply]

theorem zero_comp (d : x ≤ I) (e : y ≤ I) :
    comp x y = BOT ↔ x = BOT ∨ y = BOT := by
  constructor
  · intro h
    by_contra! n
    have w := congrArg (fun f => app f TOP) h
    change app (comp x y) TOP = app BOT TOP at w
    rw [comp_apply,live_at_top e n.2,live_at_top d n.1,bot_apply] at w
    exact Behavior.bot_ne_top (embedding.injective w.symm)
  rintro (rfl|rfl)
  · exact le_antisymm (product_le e) (embed_bot_le _)
  · exact le_antisymm (product_le_right d) (embed_bot_le _)

theorem eta_apply (a : EtaProjection) (e : y ≤ I) :
    app (piece a) y = comp (app (piece a) I) y := by
  induction a with
  | bot =>
    apply ext_app
    intro t
    simp only [show piece .bot = BOT from rfl,bot_apply,comp_apply]
  | identity =>
    apply ext_app
    intro t
    simp only [show piece .identity = I from rfl,identity_apply,comp_apply]
  | join a b ha hb =>
    rw [show piece (.join a b) = piece a ⊔ piece b from embed_sup ..,sup_app,ha,hb,sup_app,
      comp_join]
  | arrow a b _ _ =>
    apply ext_app
    intro t
    rw [comp_apply,arrow,arrow,identity_apply]
    rw [← comp_apply y,commute_comp e (bound a),comp_apply]

theorem apply_as_comp (d : x ≤ I) (e : y ≤ I) : app x y = comp (app x I) y := by
  let A := {a // piece a ≤ x}
  have u : x = ⨆ a : A, piece a.val :=
    le_antisymm (dense d (fun a k => le_iSup (fun a : A => piece a.val) ⟨a,k⟩))
      (iSup_le fun a => a.property)
  rw [u,iSup_app_left,iSup_app_left,comp_all]
  exact iSup_congr fun a => eta_apply a.val e

theorem app_le (d : x ≤ I) (e : y ≤ I) : app x y ≤ I :=
  ((app_mono d le_rfl).trans_eq (identity_apply _)).trans e

theorem point_comp (d : x ≤ I) (e : y ≤ I) :
    app (comp x y) I = comp (app x I) (app y I) := by
  rw [comp_apply,apply_as_comp d (app_le e le_rfl)]

end Deflation

end Samples

end Hstar.Observation.Completion
