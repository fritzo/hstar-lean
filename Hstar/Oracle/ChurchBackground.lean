module

import Hstar.Oracle.ChurchSpine
public import Hstar.Oracle.SpineOrder
public import Hstar.Oracle.ChurchFast
public import Hstar.Oracle.WorkComputation

/-! # Eliminating the logical rules from both outcomes of data comparison -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n}
namespace Background
open Computation
open scoped Algebra

def Extensional (A : Type) [CombinatoryAlgebra A] :=
  ∀ {x y : A}, (∀ z, x ⬝ z = y ⬝ z) → x = y

theorem remove [CombinatoryAlgebra A] (e : Extensional A) {x y : A}
    (i : ∀ a : Fin n → A, run (operations A) x a = run (operations A) y a) :
    x = y := by
  induction n generalizing x y with
  | zero => exact i Fin.elim0
  | succ n ih =>
    apply e
    intro z
    apply ih
    intro a
    have k := i (Fin.cases z a)
    simp only [run,Fin.cases_zero,Fin.cases_succ] at k
    exact k

theorem universal [CombinatoryAlgebra A] (e : Extensional A)
    {t : Church.Tree n} (i : Represents v t) (j : Represents w t) :
    (Algebra.denote (Translation.closed v) : A) = Algebra.denote (Translation.closed w) := by
  apply e
  intro r
  apply remove (n := n) e
  intro a
  exact (i (operational A) (Algebra.denote I) r a).trans
    (j (operational A) (Algebra.denote I) r a).symm

theorem equality (k : Work.Direct.equations ⊆ s) {t : Church.Tree n}
    (i : Represents v t) (j : Represents w t) :
    Proves s (.eq (Translation.closed v) (Translation.closed w)) := by
  apply Work.Direct.basic k
  apply Delta.red.beta
  exact universal Audit.open_base.ext i j

def rules := Work.Direct.equations ++ Spine.rules

theorem certified : Certified rules := by
  apply Certified.append _ Spine.certified
  apply (Work.Direct.model false (fun _ _ => none)).sub
  apply List.Subset.trans _ (Work.Direct.included false (fun _ _ => none))
  intro c h
  exact List.mem_append_left _ (List.mem_append_left _ h)

variable (fuel depth : Nat) (i : Derives (typed [] (Church.typeOf sig) v))
    (j : Derives (typed [] (Church.typeOf sig) w))

theorem decide (k : rules ⊆ s) :
    if recover fuel depth i = recover fuel depth j then
      Proves s (.eq (Translation.closed v) (Translation.closed w))
    else
      Proves s (.nle (Translation.closed v) (Translation.closed w)) ∧
      Proves s (.nle (Translation.closed w) (Translation.closed v)) := by
  split
  · rename_i h
    rw [recover_eq,recover_eq] at h
    have l : Represents v (extract j) := h ▸ (specification i).2
    exact equality (fun _ m => k (List.mem_append_left _ m)) l (specification j).2
  rename_i h
  have z : Spine.rules ⊆ s := fun _ m => k (List.mem_append_right _ m)
  exact ⟨Path.negative fuel depth i j z h,Path.negative fuel depth j i z (Ne.symm h)⟩

end Background
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
