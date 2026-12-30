module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.ChoicesTree
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.ChoicesProbe
import Hstar.Oracle.LoopAgreement

/-! # A finite program for the diagonal observation of every passing switch law
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices.Tree
open Reflection Generation DataTerms Hstar.Algebra
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app
variable {D : Completion → Prop} {m x y : Completion} {t : Tree}

section
local infixl:70 " ⋆ " => Expr.app
local notation "c" => Expr.const (α := Fin 3)
local notation "v" => Expr.var (α := Fin 3)
local notation "M" => v 2
local notation "X" => v 1
local notation "Y" => v 0

def expr : Tree → Expr (Fin 3)
  | .tip .first | .tip .high => c .top
  | .tip .second | .tip .low => c .bottom
  | .fork i j l r => M ⋆ (if i then X else Y) ⋆ (if j then X else Y) ⋆ l.expr ⋆ r.expr

def probe (t : Tree) := Expr.closeFin t.expr.bindFin.bindFin.bindFin

end

theorem probe_at (t : Tree) (m x y : Completion) :
    value t.probe ◁ m ◁ x ◁ y = run m x y TOP BOT t := by
  let _ := Loop.algebra
  rw [← Loop.denote]
  change Algebra.denote t.probe ⬝ m ⬝ x ⬝ y = _
  rw [probe,Audit.close,Audit.bind,Audit.bind,Audit.bind]
  induction t with
  | tip z =>
    cases z <;> simp only [expr,run,Leaf.read,Algebra.eval,Loop.denote,value_bot,
      Merge.value_top]
  | fork i j l r a b =>
    rw [run,← a,← b]
    cases i <;> cases j <;> rfl

theorem Law.isolated (h : t.Law D m) (f : t.Fits) (p : t.Passes) : Isolated D := by
  apply isolated_of_singletons
  intro x i
  refine ⟨value t.probe ◁ m ◁ x,fun y j => ?_⟩
  rw [probe_at]
  exact (h.exact f p i j).trans ne_comm

end Choices.Tree

end Hstar.Observation.Completion
