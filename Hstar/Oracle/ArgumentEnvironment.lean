module

public import Hstar.Oracle.ArgumentBound
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedLimits

/-! # Uniform head arguments over a finite environment -/

@[expose] public noncomputable section
namespace Hstar.Observation.Behavior
namespace Argument
local notation "BOT" => (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "K" => raise
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => Algebra.comp
variable {f g h k p : Behavior} {m n : ℕ}
open Completion (embed embed_le_iff)
local infixl:80 " •ₐ " => Completion.app

def env (ρ : Fin n → Behavior) (p : Behavior) : Fin n → Behavior := fun i => ρ i ⋅ p

def term (ρ : Fin n → Behavior) (a : Bohm n) :=
  applyEach (K ⋅ (a.bindAll.denote Fin.elim0)) (List.ofFn ρ).reverse

theorem term_at (ρ : Fin n → Behavior) (a : Bohm n) (p : Behavior) :
    term ρ a ⋅ p = a.denote (env ρ p) := by
  rw [term,each,const,feed,List.map_reverse,List.map_ofFn]
  exact Bohm.denote_bindAll a (env ρ p)

theorem terms_at (ρ : Fin n → Behavior) (ts : BohmArgs n) (p : Behavior) :
    ts.values (env ρ p) = feed (ts.elems.map (term ρ)) p := by
  rw [BohmArgs.values_elems,feed,List.map_map]
  apply List.map_congr_left
  exact fun x _ => (term_at ..).symm

theorem snoc (ys : List Behavior) (y : Behavior) (z : Completion) :
    embed (read (ys ++ [y])) •ₐ z = embed (read ys) •ₐ z •ₐ embed y := by
  approximate_completion
  rw [read_at,read_at,applyList_snoc]

theorem bound {z : Completion} (a : ∀ y : Behavior, embed (f ⋅ y) ≤ z •ₐ embed y) :
    embed f ≤ z := by
  apply Completion.le_of_app_le
  intro x
  rw [Completion.app_right]
  exact iSup_le fun y => (a y.val).trans (Completion.app_mono le_rfl y.property)

theorem head_le {x : Completion} (i : Fits h) (d : Force h x) (ys ts : List Behavior)
    (a : ∀ q, applyList q (feed ts q) ≤ applyList (h ⋅ q) ys) (p : Behavior) :
    embed (applyList p (feed ts p)) ≤ embed (read ys) •ₐ (embed p •ₐ x) := by
  obtain ⟨t,us,rfl,k,l⟩ := head_cases i d ys ts a
  have e := l p (p ⋅ (t ⋅ p))
  change embed (applyList (p ⋅ (t ⋅ p)) (feed us p)) ≤ _
  apply le_trans ((embed_le_iff ..).mpr e)
  rw [← read_at]
  exact Completion.embed_app_le le_rfl (Completion.embed_app_le le_rfl (k p))

end Argument
end Hstar.Observation.Behavior
