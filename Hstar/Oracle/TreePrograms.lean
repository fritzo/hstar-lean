module

public import Hstar.Oracle.ProductPrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Uniform equality and predicate projection for binary trees

The selector at a fork compares a pair of children using the same
recursive test twice. The leaf case delegates to the alphabet. All
programs are built under application from finite constants and the two
alphabet programs. No numbering of trees enters the construction.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
open Generation Generation.Trees Reflection ClosedLambda
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "BOT" => embed (⊥ : Behavior)

variable {α : Type} {M : Completion → Prop}

def dispatch := embed (lam3 (v0 ⋆ v2 ⋆ v1))

theorem dispatch_at (p q : Completion) :
    app (app dispatch p) q = casesOf p q := by
  apply ext_app
  intro t
  rw [casesOf,comp_apply,box_at,box_at]
  unfold dispatch
  approximate_completion
  rw [lam3_apply]
  rfl

def leftCase := app (app C dispatch) BOT
def rightCase := comp (app dispatch BOT) Horn.curryConsumer

def testStep (a : Completion) :=
  comp (app dispatch (comp leftCase a))
    (comp Horn.curryConsumer (comp (app B rightCase) (app (app S pairTest) I)))

def treeTest (a : Completion) := app Y (testStep a)

theorem testStep_at (a r : Completion) :
    app (testStep a) r =
      casesOf (comp leftCase a)
        (app Horn.curryConsumer (comp rightCase (app (app pairTest r) r))) := by
  rw [testStep,comp_apply,comp_apply,comp_apply,subs_apply,identity_apply,dispatch_at]
  rfl

theorem treeTest_unfold (a : Completion) :
    treeTest a = app (testStep a) (treeTest a) := by
  unfold treeTest
  generalize testStep a = u
  approximate_completion
  simp only [Behavior.leastFixedPoint_apply]
  exact Behavior.fixed_unfold _

theorem treeTest_leaf (a x : Completion) :
    app (treeTest a) (app leaf x) = casesOf (app a x) BOT := by
  rw [treeTest_unfold,testStep_at,cases_leaf,comp_apply,leftCase,tran_apply,dispatch_at]

theorem treeTest_fork (a u v : Completion) :
    app (treeTest a) (app (app fork u) v) =
      casesOf BOT (app Horn.curryConsumer
        (app (app (app pairTest (treeTest a)) (treeTest a)) (pair u v))) := by
  conv_lhs => rw [treeTest_unfold]
  rw [testStep_at,cases_fork,Horn.curry_at,comp_apply,rightCase,comp_apply,dispatch_at]

theorem treeTest_both (a u v x y : Completion) :
    app (app (treeTest a) (app (app fork u) v)) (app (app fork x) y) =
      app (app (app (treeTest a) u) x) (app (app (treeTest a) v) y) := by
  rw [treeTest_fork,cases_fork,Horn.curry_at,pairTest_at]

variable (A : DataPrograms α)

abbrev Nodes := {t : Completion // Tree (Set.range A.point) t}

theorem treeTest_same {t : Completion} (ht : Tree (Set.range A.point) t) :
    app (app (treeTest A.test) t) t = I := by
  induction ht with
  | seed h =>
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := h
    rw [treeTest_leaf,cases_leaf,A.same]
  | fork _ _ i j => rw [treeTest_both,i,j,identity_apply]

theorem treeTest_diff {t : Completion} (ht : Tree (Set.range A.point) t) :
    ∀ u, Tree (Set.range A.point) u → t ≠ u → app (app (treeTest A.test) t) u = BOT := by
  induction ht with
  | seed h =>
    obtain ⟨_,⟨i,rfl⟩,rfl⟩ := h
    intro u hu ne
    rw [treeTest_leaf]
    cases hu with
    | seed k =>
      obtain ⟨_,⟨j,rfl⟩,rfl⟩ := k
      rw [cases_leaf,A.diff _ _ (fun e => ne (by rw [e]))]
    | fork => rw [cases_fork,bot_apply,bot_apply]
  | @fork x y hx _ ix iy =>
    intro u hu ne
    cases hu with
    | seed k =>
      obtain ⟨z,_,rfl⟩ := k
      rw [treeTest_fork,cases_leaf,bot_apply]
    | @fork v w hv hw =>
      rw [treeTest_both]
      by_cases e : x = v
      · subst v
        rw [treeTest_same A hx,identity_apply,iy w hw (fun k => ne (by rw [k]))]
      rw [ix v hv e,bot_apply]

def trees : DataPrograms A.Nodes where
  point t := t.val
  enum := Trees.enumerate A.enum
  test := treeTest A.test
  enumerate := Trees.enumerates A.enumerates
  same t := A.treeTest_same t.property
  diff t u ne := A.treeTest_diff t.property _ u.property (fun e => ne (Subtype.ext e))

theorem treeTest_mem (m : ClosedPrograms M) {a : Completion} (ma : M a) : M (treeTest a) := by
  have l : M leftCase := m.ap (m.ap (m.finite _) (m.finite _)) (m.finite _)
  have r : M rightCase := m.compose (m.ap (m.finite _) (m.finite _)) (curry_mem m)
  exact m.ap (m.finite _) (m.compose (m.ap (m.finite _) (m.compose l ma))
    (m.compose (curry_mem m) (m.compose (m.ap (m.finite _) r)
      (m.ap (m.ap (m.finite _) (m.finite _)) (m.finite _)))))

theorem Inside.trees {D : DataPrograms α} (h : D.Inside M) (m : ClosedPrograms M) :
    D.trees.Inside M := by
  have b : M fork := m.compose (m.ap (m.finite _) (m.finite _)) (m.finite _)
  exact ⟨m.ap (m.finite _) (m.ap (m.ap (m.finite _) (m.compose h.enum (m.shift (m.finite _)))) b),
    treeTest_mem m h.test⟩

end Hstar.Observation.Completion.DataPrograms
