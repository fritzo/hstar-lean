module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.CompletedApplication
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # An unbounded grammar of candidate equations for relative comprehension
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app

inductive Leaf where
  | first | second | low | high
  deriving DecidableEq, Repr

def Leaf.read (a b : Completion) : Leaf → Completion
  | .first => a
  | .second => b
  | .low => BOT
  | .high => TOP

inductive Tree where
  | tip : Leaf → Tree
  | fork : Bool → Bool → Tree → Tree → Tree
  deriving DecidableEq, Repr

def arg (x y : Completion) (i : Bool) := if i then x else y

namespace Tree

/-- Every node may independently inspect any ordered pair of the two inputs. -/
def run (m x y a b : Completion) : Tree → Completion
  | .tip z => z.read a b
  | .fork i j l r => m ◁ arg x y i ◁ arg x y j ◁ run m x y a b l ◁ run m x y a b r

def Law (t : Tree) (D : Completion → Prop) (m : Completion) :=
  ∀ x y, D x → D y → ∀ f, run m x y (f ◁ x) (f ◁ y) t = f ◁ y

def follow (route : Bool → Bool → Bool) : Tree → Leaf
  | .tip z => z
  | .fork i j l r => if route i j then follow route l else follow route r

def left := follow (fun _ _ => true)
def right := follow (fun _ _ => false)
def unequal := follow (· == ·)

/-- The two routes taken by a correct Boolean equality test. -/
def Fits (t : Tree) := (t.left = .first ∨ t.left = .second) ∧ t.unequal = .second

def Passes (t : Tree) := t.left ≠ .second ∧ t.right ≠ .second

instance (t : Tree) : Decidable t.Fits := by unfold Fits; infer_instance
instance (t : Tree) : Decidable t.Passes := by unfold Passes; infer_instance

variable {D : Completion → Prop} {m x y a b : Completion} {t : Tree}

theorem Law.diag (h : t.Law D m) (i : D x) (a : Completion) :
    run m x x a a t = a := by
  have e := h x x i i (app (embed (Algebra.denote Term.k)) a)
  rwa [k_apply] at e

theorem mono {u v : Completion} (i : x ≤ u) (j : y ≤ v) (t : Tree) :
    run m x y a b t ≤ run m u v a b t := by
  have f (k : Bool) : arg x y k ≤ arg u v k := by cases k <;> first | exact i | exact j
  induction t with
  | tip => exact le_rfl
  | fork k l _ _ p q =>
    exact app_mono (app_mono (app_mono (app_mono le_rfl (f k)) (f l)) p) q

theorem arg_same (i : Bool) : arg x x i = x := by cases i <;> rfl

theorem left_live (l : m ◁ x ◁ x ◁ TOP ◁ BOT = TOP) (i : t.left = .first) :
    run m x x TOP BOT t = TOP := by
  induction t with
  | tip z => change z = _ at i; subst z; rfl
  | fork a b p q hp _ =>
    rw [run,arg_same,arg_same,hp i]
    exact le_antisymm (le_embed_top _) (l.ge.trans (app_mono le_rfl (embed_bot_le _)))

def Bit (u : Completion) := u = BOT ∨ u = TOP

theorem right_only (l : m ◁ x ◁ x ◁ TOP ◁ BOT = BOT)
    (r : m ◁ x ◁ x ◁ BOT ◁ TOP = TOP) (ha : Bit a) (b' : Bit b) (t : Tree) :
    run m x x a b t = t.right.read a b := by
  induction t with
  | tip => rfl
  | fork i j p q _ h =>
    rw [run,arg_same,arg_same,h]
    change _ = q.right.read a b
    have w : Bit (q.right.read a b) := by
      cases q.right
      · exact ha
      · exact b'
      · exact .inl rfl
      exact .inr rfl
    rcases w with w|w
    · rw [w]
      exact le_antisymm ((app_mono (app_mono le_rfl (le_embed_top _)) le_rfl).trans_eq l)
        (embed_bot_le _)
    rw [w]
    exact le_antisymm (le_embed_top _) (r.ge.trans (app_mono (app_mono le_rfl
      (embed_bot_le _)) le_rfl))

end Tree
end Choices

end Hstar.Observation.Completion
