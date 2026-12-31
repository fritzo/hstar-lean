module

public import Hstar.Oracle.BinaryProbe
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Completed joins of words reflect language inclusion -/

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

def reader : List Term → Term
  | [] => I
  | x :: xs => reader xs ◆ (Term.c ▹ I ▹ x)

def query (w : List Bool) := reader (args w)

def language (L : Set (List Bool)) := ⨆ u ∈ L, value (code u)

theorem reader_at (x : Term) (l : List Term) :
    app (value (reader l)) (value x) = value (Development.spine x l) := by
  induction l generalizing x with
  | nil => exact identity_apply _
  | cons y ys ih =>
    have h (a b : Completion) : app (app (value (Term.c ▹ I)) a) b = app b a := by
      rw [value_app]
      change app (app (app (embed (Algebra.denote Term.c)) (embed (Algebra.denote I))) _) _ = _
      rw [tran_apply,identity_apply]
    rw [reader,value_comp,comp_apply,value_app,h,← value_app]
    exact ih (x ▹ y)

theorem distributes {ι : Sort*} (a : ι → Completion) (l : List Term) :
    app (value (reader l)) (⨆ i, a i) = ⨆ i, app (value (reader l)) (a i) := by
  induction l generalizing a with
  | nil => simp only [reader,show value I = embed (Algebra.denote I) by rfl,identity_apply]
  | cons x xs ih =>
    have h (b : Completion) : app (value (Term.c ▹ I ▹ x)) b = app b (value x) := by
      rw [value_app,value_app]
      change app (app (app (embed (Algebra.denote Term.c)) (embed (Algebra.denote I))) _) _ = _
      rw [tran_apply,identity_apply]
    simp only [reader,value_comp,comp_apply,h,iSup_app_left,ih]

theorem test_one (u v : List Bool) :
    app (value (query v)) (value (code u)) = if u = v then TOP else BOT := by
  have d : Work.Direct.equations ⊆ Background.rules := fun _ h => List.mem_append_left _ h
  rw [query,reader_at,(equation d u v).sound Background.certified]
  split
  · exact Merge.value_top
  · exact DataTerms.value_bot

open Classical in
theorem test_language (L : Set (List Bool)) (v : List Bool) :
    app (value (query v)) (language L) = if v ∈ L then TOP else BOT := by
  classical
  simp only [language,query,distributes]
  split
  · rename_i h
    apply le_antisymm (le_embed_top _)
    apply le_iSup_of_le v
    apply le_iSup_of_le h
    exact ((test_one v v).trans (ite_eq_left rfl)).symm.le
  rename_i h
  refine le_antisymm (iSup_le fun u => iSup_le fun j => ?_) (embed_bot_le _)
  exact ((test_one u v).trans (ite_eq_right (fun e : u = v => h (e ▸ j)))).le

theorem inclusion : language L ≤ language M ↔ L ⊆ M := by
  constructor
  · intro h u i
    by_contra j
    have t := app_mono (le_refl (value (query u))) h
    rw [test_language,test_language,ite_eq_left i,ite_eq_right j] at t
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) t))
  exact fun h => iSup_le fun u => iSup_le fun j => le_iSup_of_le u (le_iSup_of_le (h j) le_rfl)

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
