module

public import Hstar.Oracle.SequentInduction
import Hstar.Oracle.SequentTransfer

/-! # Two guarded sorts and an arbitrary substitution-stable membership test
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Sequent
open Shallow
open Power (Base Ctx Var Pred)
open Power.Base
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Basis.hd B)
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "K" => (Basis.k B)
local notation "comp" => (Basis.dot B)
local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "pack" => repack U
local notation "Q" => Cell U

structure Sorts (U : Type) [Frame U] where
  data : Cell U
  sets : Cell U
  mem : Membership (basis U) (Cell.pull (U := U))

namespace Sorts
variable (s : Sorts U)

def guard : Base → Q
  | .num => s.data
  | .sets => s.sets

def env : Ctx → Q
  | [] => unit
  | t :: Γ => ((s.guard t).pull hd).meet ((env Γ).pull tl)

def lang : Language B (Cell U) where
  eq := Cell.eq
  imp := arrow
  meet := Cell.meet
  bind a := bound (s.guard a)
  pull := Cell.pull
  action := Cell.pull_pull
  eq_pull := Cell.eq_pull
  imp_pull := arrow_pull
  meet_pull := Cell.meet_pull
  bind_pull a p t := bound_pull (s.guard a) p t
  membership := s.mem

def holds (p : U) := s.mem.test hd (comp p tl)

def matchesOn (q : Q) :=
  bound s.data (iffQuery (s.holds hd) (q.pull ((B).lift tl)))

def names (q : Q) := (s.sets.pull hd).meet (s.matchesOn q)

theorem holds_lift (p f : U) :
    (s.holds p).pull ((B).lift f) = s.holds (comp p f) := by
  rw [holds, Basis.lift, s.mem.action, (B).hd_push,(B).assoc,(B).tl_push,← (B).assoc]
  rfl

theorem induct_eq (p : U) : s.lang.inductOn p = inductionQuery s.data (s.holds p) := by
  have e : (s.holds p).pull (start U) = s.mem.test (B).zeroT p := by
    rw [holds, start, Basis.plug, s.mem.action,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  have f : (s.holds p).pull (advance U) = s.mem.test (comp (B).inr hd) (comp p tl) := by
    rw [holds, advance, s.mem.action,(B).hd_push,(B).assoc,(B).tl_push]
  rw [inductionQuery,e,f]
  rfl

theorem names_pack (q : Q) : (s.names q).pull pack = s.names q := by
  have h : comp ((B).lift tl) ((B).lift pack) = (B).lift tl := by
    rw [show comp ((B).lift tl) ((B).lift pack) = (B).lift (comp tl pack)
      from (B).lift_dot _ _,repack,(B).tl_push]
  simp only [names,matchesOn,bound_pull,iffQuery,Cell.meet_pull,arrow_pull,holds_lift,
    Cell.pull_pull,h,show comp hd pack = hd from (B).fst _ _]

variable {r : Cell U → Cell U → Prop}

theorem lookup (c : Core r) {Γ : Ctx} {a : Base} (i : Var Γ a) :
    r (s.env Γ) ((s.guard a).pull (proj B i)) := by
  induction i with
  | here => exact c.left _ _
  | there _ h =>
    have e := c.pull h tl
    rw [Cell.pull_pull] at e
    exact c.trans (c.right _ _) e

theorem collect_iff (c : Logic r) (q : Q) :
    r unit (s.lang.collect q) ↔ Covers r (s.names q) := by
  change r unit (arrow (bound s.sets (arrow (s.matchesOn q) fail)) fail) ↔ _
  rw [c.negate,covers_iff c.toCore,existsArg]
  have both (p : Q) :
      r p (bound s.sets (arrow (s.matchesOn q) fail)) ↔ r p (s.names q).neg.all := by
    rw [c.limit,c.universal,arrow_pull,fail_pull,c.residuate,neg_pull,c.negation,
      names,Cell.meet_pull,Cell.pull_pull,show comp hd pack = hd from (B).fst _ _]
    exact ⟨fun h => c.trans (c.pair (c.pair (c.left _ _) (c.trans (c.right _ _) (c.left _ _)))
      (c.trans (c.right _ _) (c.right _ _))) h,
      fun h => c.trans (c.pair (c.trans (c.left _ _) (c.left _ _))
        (c.pair (c.trans (c.left _ _) (c.right _ _)) (c.right _ _))) h⟩
  exact ⟨fun h => c.trans h (c.contra ((both _).mpr (c.refl _))),
    fun h => c.trans h (c.contra ((both _).mp (c.refl _)))⟩

def Initial (r : Q → Q → Prop) := r s.sets (inductionQuery s.data (s.holds I))

theorem inducts (c : Logic r) (a : s.Initial r) (p : U) :
    r (s.sets.pull p) (s.lang.inductOn p) := by
  have h := c.pull a p
  rwa [induction_pull,holds_lift,(B).left,← s.induct_eq] at h

theorem induction (c : Logic r) (g : Growth r s.data) (a : s.Initial r)
    {q : Q} (w : Covers r (s.names q)) : r unit (inductionQuery s.data q) := by
  apply w
  rw [names_pack,induction_pull]
  have h := s.inducts c a hd
  rw [induct_eq] at h
  exact c.transfer g (u := s.holds hd) (c.right _ _) (c.trans (c.left _ _) h)

theorem weaken (c : Logic r) (Γ : Power.Ctx) :
    r (s.env Γ) (context s.data Γ) := by
  induction Γ with
  | nil => exact c.refl _
  | cons t _ h =>
    apply c.meetMono _ (c.pull h _)
    cases t with
    | num => exact c.refl _
    | sets =>
      rw [guardFor,unit_pull]
      exact c.truth _

end Sorts
end Sequent

end Hstar.Observation.Completion.Reflection
