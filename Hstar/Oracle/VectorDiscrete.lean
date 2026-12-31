module

public import Hstar.Oracle.LeanVectorArrows
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.CompletedLimits

/-! # An increasing step between total Boolean vector programs leaves the Lean operation unchanged -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)

open StreamOrder (bit bit_separated)

theorem bit_order {a b : Bool} (h : bit a ≤ bit b) : a = b := by
  obtain ⟨p,i,j⟩ := bit_separated a
  by_contra k
  have e := app_mono (le_refl p) h
  rw [i,j _ (Ne.symm k)] at e
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm e (embed_bot_le _)))

theorem list_order {l m : List Bool} (k : l.length = m.length)
    (i : encode (l.map bit) ≤ encode (m.map bit)) : l = m := by
  induction l generalizing m with
  | nil => simpa using k.symm
  | cons a l ih =>
    cases m with
    | nil => simp at k
    | cons b m =>
      simp only [List.map_cons,encode] at i
      have h := app_mono (le_refl (value head)) i
      have t := app_mono (le_refl (value rest)) i
      rw [head_at,head_at] at h
      rw [rest_at,rest_at] at t
      rw [bit_order h,ih (Nat.succ.inj k) t]

theorem value_order {n : ℕ} {x y : Vector Bool n} (h : name bit x ≤ name bit y) : x = y :=
  Vector.toList_inj.mp (list_order (by simp) h)

variable {F G : Arrow Bool Bool} {f g : Completion}

theorem rigid (i : Runs bit bit f F) (j : Runs bit bit g G) (k : f ≤ g) : F = G := by
  funext n x
  apply value_order
  rw [← i,← j]
  exact app_mono (app_mono k le_rfl) le_rfl

theorem first_stage {t : ℕ → Term} (i : Runs bit bit (⨆ n, value (t n)) F)
    (j : ∃ G, Runs bit bit (value (t 0)) G) : Runs bit bit (value (t 0)) F := by
  obtain ⟨G,j⟩ := j
  have k := rigid j i (le_iSup (fun n => value (t n)) 0)
  exact k ▸ j

end Hstar.Observation.Completion.ScottData.LeanVec
