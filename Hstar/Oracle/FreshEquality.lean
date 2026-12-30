module

public import Hstar.Oracle.FreshJudgment
import Hstar.Oracle.QueryAction

/-! # A diagonal and one contextual replacement rule

One equation on the identity and one substitution pattern on a triple
suffice for all instances of equality used by the proof translation.
The replacement pattern retains the same environment on both sides.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)

def fst := comp hd hd
def snd := comp tl hd
def keep (x : Completion) := concrete.push x tl

structure Logic (r : Query → Query → Prop) : Prop extends Core r where
  truth : ∀ p, r p unit
  diagonal : r unit (Query.eq I I)
  replace : ∀ p : Query, r ((Query.eq fst snd).meet (p.pull (keep snd))) (p.pull (keep fst))

theorem logicModel : Logic Implies where
  toCore := model
  truth _ e _ := unit_at e
  diagonal _ _ := (Query.eq_at _ _ _).mpr rfl
  replace p e h := by
    rw [Query.meet_at,Query.eq_at,Query.pull_at,keep,push_at] at h
    rw [Query.pull_at,keep,push_at,h.1]
    exact h.2

theorem push_comp (x y t : Completion) :
    comp (concrete.push x y) t = concrete.push (comp x t) (comp y t) :=
  concrete.push_dot _ _ _

theorem hd_push (x y : Completion) : comp hd (concrete.push x y) = x := concrete.fst _ _
theorem tl_push (x y : Completion) : comp tl (concrete.push x y) = y := concrete.snd _ _
theorem assoc (x y z : Completion) : comp (comp x y) z = comp x (comp y z) := concrete.assoc _ _ _
theorem id_comp (x : Completion) : comp I x = x := concrete.left _
theorem comp_id (x : Completion) : comp x I = x := concrete.right _

namespace Logic
variable {r : Query → Query → Prop} (c : Logic r) {p q : Query} {x y : Completion}
include c

theorem identity (p : Query) (x : Completion) : r p (Query.eq x x) := by
  have e := c.pull c.diagonal x
  rw [unit_pull,Query.eq_pull,id_comp] at e
  exact c.trans (c.truth _) e

theorem substitute (x y : Completion) (p : Query) :
    r ((Query.eq x y).meet (p.pull (concrete.plug y))) (p.pull (concrete.plug x)) := by
  have h := c.pull (c.replace p) (concrete.push (concrete.push x y) I)
  simp only [Query.meet_pull,Query.eq_pull,Query.pull_pull,fst,snd,keep,push_comp,assoc,
    hd_push,tl_push] at h
  exact h

theorem replaceIn (h : r p (Query.eq x y)) (k : r p (q.pull (concrete.plug y))) :
    r p (q.pull (concrete.plug x)) := c.trans (c.pair h k) (c.substitute _ _ _)

theorem congruence (h : r p (Query.eq x y)) (f : Completion) :
    r p (Query.eq (comp f x) (comp f y)) := by
  let q := Query.eq (comp f hd) (comp (comp f y) tl)
  have e (u : Completion) : q.pull (concrete.plug u) = Query.eq (comp f u) (comp f y) := by
    change (Query.eq _ _).pull (concrete.push u I) = _
    rw [Query.eq_pull,assoc,hd_push,assoc,tl_push,comp_id]
  rw [← e]
  apply c.replaceIn h
  rw [e]
  exact c.identity _ _

theorem flatten (p q : Query) : r unit (encoded p q) ↔ r p q :=
  c.toCore.fold c.truth p q

end Logic
end Hstar.Observation.Completion.Reflection.Small
