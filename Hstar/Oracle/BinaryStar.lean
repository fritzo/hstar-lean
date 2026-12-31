module

public import Hstar.Oracle.BinaryRepresentation
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.RelationLimits
import Hstar.Oracle.Callback

/-! # Scott closure realizes Kleene star on represented languages -/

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
local notation "V" => embed (Algebra.denote Term.closure)
local notation "idC" => embed (Algebra.denote Term.identity)
variable {x y : Completion}

theorem Realizes.union (i : Realizes x L) (j : Realizes y M) :
    Realizes (x ⊔ y) (L ∪ M) := by
  have a : ∀ b : Bool, Realizes (if b then x else y) (if b then L else M) := by
    intro b
    cases b
    · exact j
    · exact i
  have e : (⋃ b : Bool, if b then L else M) = L ∪ M := by
    ext w
    simp [Bool.exists_bool,or_comm]
  simpa only [e,iSup_bool_eq,ite_true,Bool.false_eq_true,ite_false] using Realizes.sup a

def rounds (x : Completion) : Nat → Completion
  | 0 => idC
  | n+1 => idC ⊔ comp x (rounds x n)

def bounded (L : Set (List Bool)) : Nat → Set (List Bool)
  | 0 => {[]}
  | n+1 => {[]} ∪ times L (bounded L n)

def star (L : Set (List Bool)) := ⋃ n, bounded L n

theorem step_le (x t : Completion) (n : Nat) :
    app (rounds x n) t ≤ app (rounds x (n+1)) t := by
  induction n with
  | zero => exact app_mono le_sup_left le_rfl
  | succ n ih =>
    simp only [rounds,sup_app,comp_apply] at ih ⊢
    exact sup_le_sup le_rfl (app_mono le_rfl ih)

theorem unfold (x : Completion) : app V x = ⨆ n, rounds x n := by
  apply ext_app; intro t
  rw [iSup_app_left]
  apply le_antisymm
  · apply closure_le
    · exact le_iSup_of_le 0 (identity_apply t).symm.le
    have m := monotone_nat_of_le_succ (step_le x t)
    rw [app_directed _ m.directed_le]
    refine iSup_le fun n => le_iSup_of_le (n+1) ?_
    rw [rounds,sup_app,comp_apply]
    exact le_sup_right
  refine iSup_le fun n => ?_
  induction n with
  | zero => exact (identity_apply t).le.trans (le_closure x t)
  | succ n ih =>
    rw [rounds,sup_app,identity_apply,comp_apply]
    exact sup_le (le_closure x t) ((app_mono le_rfl ih).trans (map_closure_le x t))

theorem Realizes.closure (i : Realizes x L) : Realizes (app V x) (star L) := by
  rw [unfold]
  apply Realizes.sup
  intro n
  induction n with
  | zero => exact Realizes.word []
  | succ n ih => exact (Realizes.word []).union (i.times_closed ih)

end Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native.Binary
