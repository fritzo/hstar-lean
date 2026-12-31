module

public import Hstar.Oracle.PrincipalTypes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A finite left adjoint to the composition combinator

The value at y is the supremum over all applications bounded by y.
A single call to the binder for vanishing pairs suffices.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
open Hstar.ClosedLambda
local notation "Z" => embed (Algebra.denote boundPairs)

namespace Choice
def body : Behavior :=
  lam4 (v3 ⋆ (cst (Algebra.denote .j) ⋆ v1 ⋆ (cst (Algebra.denote .k) ⋆ v2)) ⋆ v0)

theorem body_at (q y a x : Completion) :
    embed body ⋅ q ⋅ y ⋅ a ⋅ x = q ⋅ (a ⊔ K ⋅ y) ⋅ x := by
  rw [← j_apply]
  approximate_completion
  unfold body
  beta

/-- Lambda q y. Z (lambda a x. q (a join K y) x). -/
def term : Term := .comp (.app .b boundPairs) (termOf body)
def L := embed (Algebra.denote term)

theorem at_arg (q y : Completion) : L ⋅ q ⋅ y = Z ⋅ (embed body ⋅ q ⋅ y) := by
  have e : L = (B ⋅ Z) ◆ embed body := by
    unfold L term Term.comp comp
    simp only [app_embed]
    exact congrArg (fun v => embed (Behavior.app
      (Algebra.denote (.app .b (.app .b boundPairs))) v)) (denote_termOf body)
  rw [e,comp_apply]
  exact comp_apply ..

theorem image (q y : Completion) :
    L ⋅ q ⋅ y = ⨆ x, q ⋅ Principal.arr x y ⋅ x := by
  rw [at_arg,boundPairs_apply]
  simp only [body_at,Principal.arr]

theorem image_le (q y z : Completion) :
    L ⋅ q ⋅ y ≤ z ↔ ∀ f x, f ⋅ x ≤ y → q ⋅ f ⋅ x ≤ z := by
  rw [image,iSup_le_iff]
  exact ⟨fun k f x h =>
    (app_mono (app_mono le_rfl ((Principal.arr_iff ..).mpr h)) le_rfl).trans (k x),
    fun k x => k _ x ((Principal.arr_iff ..).mp le_rfl)⟩

theorem adjoint (q p : Completion) : L ⋅ q ≤ p ↔ q ≤ B ⋅ p := by
  constructor
  · intro h
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    change _ ≤ (p ◆ f) ⋅ x
    rw [comp_apply]
    exact (image_le _ _ _).mp (app_mono h le_rfl) _ _ le_rfl
  intro h
  apply le_of_app_le
  intro y
  apply (image_le ..).mpr
  intro f x k
  have t := app_mono (app_mono h (le_refl f)) (le_refl x)
  exact t.trans ((comp_apply ..).le.trans (app_mono le_rfl k))

theorem reflect (p q : Completion) : B ⋅ p ≤ B ⋅ q ↔ p ≤ q := by
  refine ⟨fun h => ?_,fun h => app_mono le_rfl h⟩
  apply le_of_app_le
  intro x
  have k : (p ◆ I) ⋅ x ≤ (q ◆ I) ⋅ x := app_mono (app_mono h le_rfl) le_rfl
  rwa [comp_apply,comp_apply,identity_apply] at k

theorem retract (p : Completion) : L ⋅ (B ⋅ p) = p :=
  le_antisymm ((adjoint ..).mpr le_rfl) ((reflect ..).mp ((adjoint ..).mp le_rfl))

theorem expand (p : Completion) : p ≤ B ⋅ (L ⋅ p) := (adjoint ..).mp le_rfl

theorem zero (q : Completion) : L ⋅ q ⋅ BOT = Z ⋅ q := by
  suffices a : ∀ z, L ⋅ q ⋅ BOT ≤ z ↔ Z ⋅ q ≤ z from
    le_antisymm ((a _).mpr le_rfl) ((a _).mp le_rfl)
  intro z
  rw [image_le,boundPairs_le_iff]
  simp only [show ∀ v, v ≤ BOT ↔ v = BOT from
    fun v => ⟨fun h => le_antisymm h (embed_bot_le _),fun h => h.le⟩]

end Choice
end Dependent
end Hstar.Observation.Completion
