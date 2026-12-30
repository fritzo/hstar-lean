module

public import Hstar.Oracle.FlatModel
import Hstar.Oracle.CompletedOrder

/-! # Exact semantic content of the one-variable comprehension clause
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Shallow
open Shallow.Basis (concrete hd_pair tl_pair push_at)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "conj" => concrete.push
local notation "deny" => concrete.all
local notation "fail" => concrete.atom (concrete.ap concrete.k concrete.bot)
  (concrete.ap concrete.k concrete.top)
local infixr:60 " ◆ " => concrete.dot

namespace Semantic
abbrev neg (p : Completion) := deny (p ◆ tl)
def imp (p q : Completion) := neg (conj p (neg q))
def both (p q : Completion) := conj (imp p q) (imp q p)

def matchesOn (d m q : Completion) :=
  let t := q ◆ concrete.lift tl
  deny (neg (imp (d ◆ hd) (both m t)))

variable {p q d m : Completion}

theorem form_imp (i : Form p) (j : Form q) : Form (imp p q) :=
  (i.push j.neg).neg

theorem holds_imp (i : Form p) (j : Form q) (e : Completion) :
    Holds (imp p q) e ↔ (Holds p e → Holds q e) := by
  rw [imp,holds_neg (i.push j.neg),holds_push,holds_neg j,not_and,not_not]

theorem form_both (i : Form p) (j : Form q) : Form (both p q) :=
  (form_imp i j).push (form_imp j i)

theorem holds_both (i : Form p) (j : Form q) (e : Completion) :
    Holds (both p q) e ↔ (Holds p e ↔ Holds q e) := by
  rw [both,holds_push,holds_imp i j,holds_imp j i,← iff_iff_implies_and_implies]

variable (hdm : Form d) (hm : Form m) (hq : Form q)
include hdm hm hq

theorem form_matches : Form (matchesOn d m q) :=
  (form_imp (hdm.pull _) (form_both hm (hq.pull _))).neg.all

theorem holds_matches (y e : Completion) :
    Holds (matchesOn d m q) (pair y e) ↔
      ∀ x, Holds d x → (Holds m (pair x (pair y e)) ↔ Holds q (pair x e)) := by
  let z := form_both hm (hq.pull (concrete.lift tl))
  let w := form_imp (hdm.pull hd) z
  rw [matchesOn,holds_all w.neg.all]
  apply forall_congr'
  intro x
  rw [holds_neg w,not_not,holds_imp (hdm.pull _) z,holds_both hm (hq.pull _),
    holds_dot,hd_pair,holds_dot,Basis.lift,push_at,hd_pair]
  rw [show app (tl ◆ tl) (pair x (pair y e)) = e by
    change app (Completion.comp _ _) _ = _
    rw [comp_apply,tl_pair,tl_pair]]

theorem collect_iff :
    Seq (deny (matchesOn d m q)) fail ↔
      ∀ e, ∃ y, ∀ x, Holds d x → (Holds m (pair x (pair y e)) ↔ Holds q (pair x e)) := by
  have i := (form_matches hdm hm hq).all
  constructor
  · intro h e
    by_contra k
    apply not_holds_fail e
    apply h.apply
    rw [holds_all i]
    intro y t
    exact k ⟨y,(holds_matches hdm hm hq y e).mp t⟩
  intro f
  refine ⟨i,Form.atom _ _,fun e u => ?_⟩
  obtain ⟨y,j⟩ := f e
  exact ((holds_all i e).mp u y ((holds_matches hdm hm hq y e).mpr j)).elim
end Semantic

end Flat

end Hstar.Observation.Completion.Reflection
