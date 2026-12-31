module

public import Hstar.Oracle.BinaryRead
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Reading composition by a language as concatenation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
open scoped Algebra
open Work
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "P" => Term.pair
local notation "Z" => Term.bottom
local notation "T" => Term.top
variable {A : Type} [CombinatoryAlgebra A] {u v : List Bool}
local notation "V(" t ")" => (Algebra.denote t : A)
open DataTerms (value value_app value_comp)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {L M : Set (List Bool)}

theorem accepts : Accept (language L) u ↔ u ∈ L := by
  classical
  unfold Accept
  rw [test_language]
  split
  · rename_i h
    exact iff_of_true (fun e => Behavior.bot_ne_top (embedding.injective e.symm)) h
  · rename_i h
    exact iff_of_false (fun e => e rfl) h

theorem accepts_sup {ι : Sort*} (a : ι → Completion) (v : List Bool) :
    Accept (⨆ i, a i) v ↔ ∃ i, Accept (a i) v := by
  unfold Accept query
  rw [distributes]
  constructor
  · intro h
    by_contra! j
    exact h (le_antisymm (iSup_le fun i => (j i).le) (embed_bot_le _))
  rintro ⟨i,j⟩ e
  exact j (le_antisymm ((le_iSup _ i).trans_eq e) (embed_bot_le _))

theorem compose_sup {ι : Sort*} (a : ι → Completion) (x : Completion) :
    comp (⨆ i, a i) x = ⨆ i, comp (a i) x := by
  apply ext_app
  intro y
  simp only [comp_apply,iSup_app_left]

theorem action (L : Set (List Bool)) (x : Completion) (v : List Bool) :
    Accept (comp (language L) x) v ↔ ∃ u ∈ L, ∃ w, v = u ++ w ∧ Accept x w := by
  simp only [language,compose_sup,accepts_sup,word_before,exists_prop]

theorem concat (L M : Set (List Bool)) (v : List Bool) :
    Accept (comp (language L) (language M)) v ↔ ∃ u ∈ L, ∃ w, v = u ++ w ∧ w ∈ M := by
  simp only [action,accepts]

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
