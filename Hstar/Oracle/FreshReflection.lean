module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.RankedQueries
import Hstar.Oracle.QueryAction

/-! # Fresh variables as ordinary projections

One binary relation between ranked programs expresses conditional
validity. Introduction of a successor rank uses the first field as a
challenge and the second as the old environment. Its converse is the
single generic instance of elimination.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

/-- A query whose zero-rank equation is impossible. -/
def fail := Query.eq BOT TOP
def unit := Query.eq BOT BOT

def challenge (n : ℕ) (f : Completion) : Query :=
  ⟨n,app (app S (comp f tl)) hd⟩

def pack := concrete.push hd tl

theorem fail_at (x : Completion) : ¬ fail.Accepts x := by
  rw [fail,Query.eq_at,bot_apply,top_apply]
  exact fun h => Behavior.bot_ne_top (embedding.injective h)

theorem unit_at (x : Completion) : unit.Accepts x := (Query.eq_at _ _ _).mpr rfl

theorem pull_id (p : Query) : p.pull I = p := by
  cases p
  simp only [Query.pull,show ∀ x, comp x I = x from concrete.right]

theorem fail_pull (x : Completion) : fail.pull x = fail := by
  have a : comp BOT x = BOT := ext_app fun t => by rw [comp_apply,bot_apply,bot_apply]
  have b : comp TOP x = TOP := ext_app fun t => by rw [comp_apply,top_apply,top_apply]
  rw [fail,Query.eq_pull,a,b]

theorem neg_pull (p : Query) (x : Completion) : p.neg.pull x = (p.pull x).neg := by
  unfold Query.neg Query.pull
  exact congrArg (Query.mk _) (concrete.assoc _ _ _)

theorem challenge_at (n : ℕ) (f w : Completion) :
    (challenge n f).Accepts w ↔ Holds n (app (app f (app tl w)) (app hd w)) := by
  simp only [challenge,Query.Accepts,subs_apply,comp_apply]

theorem challenge_neg (p : Query) : challenge p.rank (comp K p.body) = p.pull tl := by
  unfold challenge Query.pull
  apply congrArg (Query.mk _)
  apply ext_app
  intro w
  rw [subs_apply,comp_apply,comp_apply,k_apply,comp_apply]

def Implies (p q : Query) := ∀ x, p.Accepts x → q.Accepts x

theorem fresh_iff (p : Query) (n : ℕ) (f : Completion) :
    Implies p ⟨n+1,f⟩ ↔ Implies ((p.pull tl).meet (challenge n f)) fail := by
  constructor
  · intro h w hw
    rw [Query.meet_at,Query.pull_at,challenge_at] at hw
    exact (h _ hw.1 (app hd w) hw.2).elim
  intro h x hx y hy
  apply fail_at (pair y x)
  apply h
  rw [Query.meet_at,Query.pull_at,challenge_at,hd_pair,tl_pair]
  exact ⟨hx,hy⟩

/-- Only positive Horn clauses are needed. Each equivalence stands for
two rules. The last two fields express the two directions of separation
at rank zero. -/
structure Core (r : Query → Query → Prop) : Prop where
  refl : ∀ p, r p p
  trans : ∀ {p q t}, r p q → r q t → r p t
  pull : ∀ {p q}, r p q → ∀ x, r (p.pull x) (q.pull x)
  left : ∀ p q : Query, r (p.meet q) p
  right : ∀ p q : Query, r (p.meet q) q
  pair : ∀ {p q t}, r p q → r p t → r p (q.meet t)
  fresh : ∀ p n f, r p ⟨n+1,f⟩ ↔ r ((p.pull tl).meet (challenge n f)) fail
  raise : ∀ f, r ⟨0,f⟩ ⟨1,promote 0 f⟩
  lower : ∀ f, r ⟨1,promote 0 f⟩ ⟨0,f⟩

theorem model : Core Implies where
  refl _ _ h := h
  trans h g x m := g x (h x m)
  pull h _ _ m := (Query.pull_at _ _ _).mpr (h _ ((Query.pull_at _ _ _).mp m))
  left _ _ _ m := ((Query.meet_at _ _ _).mp m).1
  right _ _ _ m := ((Query.meet_at _ _ _).mp m).2
  pair h g x m := (Query.meet_at _ _ _).mpr ⟨h x m,g x m⟩
  fresh := fresh_iff
  raise _ _ h := (promote_at 0 _ _).mpr h
  lower _ _ h := (promote_at 0 _ _).mp h

end Hstar.Observation.Completion.Reflection.Small
