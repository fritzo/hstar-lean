module

public import Hstar.Oracle.Polar
public import Hstar.Oracle.LocalJoinMeaning
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.UpperBoxes

/-! # The double orthogonal formula in the completed algebra
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Shallow
open LocalJoin (allQ form_univ holds_univ)
namespace Double
open Shallow.Basis (concrete hd_pair tl_pair)
open Semantic (imp form_imp holds_imp both form_both holds_both)
local infixl:70 " ◁ " => app
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "Z" => app K BOT
local notation "M" => concrete.atom
local infixr:60 " ◆ " => concrete.dot

def zero (u v : Completion) := M (concrete.sub u v) Z
def allY (q : Completion) :=
  allQ (imp (q ◆ LocalJoin.dropThree) (zero (H ◆ T) H))
def polar (q : Completion) := allQ (imp (allY q) (zero H (H ◆ T)))

theorem sub_at (x y t : Completion) :
    app (concrete.sub x y) t = app (app x t) (app y t) := subs_apply _ _ _

theorem zero_at (u v e : Completion) :
    Holds (zero u v) e ↔ u ◁ e ◁ (v ◁ e) = BOT := by
  rw [zero,holds_atom,sub_at,k_apply]

theorem tail_at (x y e : Completion) : (H ◆ T) ◁ (pair x (pair y e)) = y := by
  change Completion.comp _ _ ◁ _ = _
  rw [comp_apply,tl_pair,hd_pair]

variable {m q : Completion}
theorem zero_form (u v : Completion) : Form (zero u v) := Form.atom _ _

variable (hq : Form q)
include hq
theorem allY_form : Form (allY q) :=
  form_univ (form_imp (hq.pull _) (zero_form _ _))

theorem allY_at (z x p e : Completion) :
    Holds (allY q) (pair z (pair x (pair p e))) ↔
      Polar.vanish (fun y => Holds q (pair y e)) z := by
  rw [allY,holds_univ (form_imp (hq.pull _) (zero_form _ _))]
  apply forall_congr'
  intro y
  rw [holds_imp (hq.pull _) (zero_form _ _),holds_dot,LocalJoin.three_at,zero_at,hd_pair,tail_at]

theorem closed_form : Form (polar q) := form_univ (form_imp (allY_form hq) (zero_form _ _))

theorem closed_at (x p e : Completion) :
    Holds (polar q) (pair x (pair p e)) ↔ Polar.closure (fun y => Holds q (pair y e)) x := by
  rw [polar,holds_univ (form_imp (allY_form hq) (zero_form _ _))]
  apply forall_congr'
  intro z
  rw [holds_imp (allY_form hq) (zero_form _ _),allY_at hq,zero_at,hd_pair,tail_at]

theorem row_at (hm : Form m) (p e : Completion)
    (i : ∀ x, Holds m (pair x (pair p e)) ↔ Upper.Contains p x) :
    Holds (allQ (Semantic.both m (polar q))) (pair p e) ↔
      ∀ x, Upper.Contains p x ↔ Polar.closure (fun y => Holds q (pair y e)) x := by
  rw [holds_univ (form_both hm (closed_form hq))]
  apply forall_congr'
  intro x
  rw [holds_both hm (closed_form hq),closed_at hq,i]

end Double

end Flat

end Hstar.Observation.Completion.Reflection
