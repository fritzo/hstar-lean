module

public import Hstar.Oracle.BoardShortcut
public import Hstar.Oracle.GuardComparison
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # The exact role of program order for zero tests
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

open Spelling
variable {a : Alphabet}

def Inclusion (a : Alphabet) (f g : Term) :=
  Fast (address a (zeroTest f)) (address a (zeroTest g))

theorem include_zeros {f g : Term} (b : Finite.Below a g (Term.div ◆ f)) : Inclusion a f g :=
  .given (.zeros b)

theorem zero_order (h : a.Valid) {f g : Term} (d : Inclusion a f g) :
    value g ≤ comp (embed Behavior.div) (value f) := by
  unfold Inclusion address at d
  rw [Raw.key_eq,Raw.key_eq] at d
  have u := (fast_sound h d).read h
  rw [Kernel.consequence]
  simpa only [Finite.Implies,zeroTest,Raw.eq_eq,Finite.eq_at,run_code,DataTerms.value_bot,
    bot_apply] using u

/-- Relative completeness on the zero-test fragment when the
background proves this one valid inequality. -/
theorem zero_iff (h : a.Valid) (f g : Term)
    (reflects : value g ≤ comp (embed Behavior.div) (value f) →
      Finite.Below a g (Term.div ◆ f)) :
    Inclusion a f g ↔ value g ≤ comp (embed Behavior.div) (value f) :=
  ⟨zero_order h,fun b => include_zeros (reflects b)⟩

theorem extensional_iff (h : a.Valid) (f g : Term) :
    Inclusion (extensional a) f g ↔ value g ≤ comp (embed Behavior.div) (value f) := by
  apply zero_iff (extensional_valid h)
  intro b
  rw [Finite.Below,extensional_eq h,Term.join,DataTerms.value_app,DataTerms.value_app,
    show value .j = embed (Algebra.denote Term.j) from rfl,j_apply,sup_eq_right,
    DataTerms.value_comp,Merge.value_div]
  exact b

/-- Ordinary order is strictly stronger than the order on zero sets,
even between finite tests with a common zero. -/
theorem strict (h : a.Valid) :
    Inclusion (extensional a) .identity .div ∧
      Inclusion (extensional a) .div .identity ∧ ¬ value .div ≤ value .identity := by
  rw [extensional_iff h,extensional_iff h,Kernel.consequence,Kernel.consequence]
  have ii : value .identity = I := rfl
  have d (x : Completion) : app (embed Behavior.div) x = BOT ↔ x = BOT := by
    by_cases e : x = BOT
    · rw [e,app_embed,Behavior.div_bot]
    rw [Kernel.nonzero e]
    exact iff_of_false (fun m => Behavior.bot_ne_top (embedding.injective m.symm)) e
  rw [Merge.value_div,ii]
  refine ⟨fun x b => (d _).mpr (by rwa [identity_apply] at b),
    fun x b => by rw [identity_apply]; exact (d _).mp b,fun bad => ?_⟩
  have ne : I ≠ BOT := fun e => Behavior.bot_ne_top (embedding.injective
    (show BOT = TOP from by rw [← identity_apply TOP,e,bot_apply]))
  have k := app_mono bad (le_refl I)
  rw [Kernel.nonzero ne,identity_apply] at k
  have m := app_mono k (le_refl BOT)
  rw [top_apply,identity_apply] at m
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) m))

end Hstar.Observation.Completion.Reflection.Board
