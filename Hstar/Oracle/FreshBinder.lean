module

public import Hstar.Oracle.FreshLogic
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.QueryAction

/-! # Binders from generic challenges

The true right adjoint tests the body on repacked arguments. Eliminating
at a particular term and introducing with an unrestricted variable are
both consequences. A guard can be an arbitrary ranked predicate.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

theorem unit_pull (x : Completion) : unit.pull x = unit := by
  have a : comp BOT x = BOT := ext_app fun t => by rw [comp_apply,bot_apply,bot_apply]
  rw [unit,Query.eq_pull,a]

theorem challenge_all (p : Query) :
    challenge p.neg.rank p.all.body = (p.pull pack).neg := by
  rw [← neg_pull]
  unfold Query.pull challenge
  apply congrArg (Query.mk _)
  apply ext_app
  intro w
  simp only [subs_apply,comp_apply,Query.all,Query.exclude,Query.pull,Horn.curry_at,
    push_at,hd_pair,tl_pair,pack]

def bound (g p : Query) := (arrow (g.pull hd) p).all

theorem bound_pull (g p : Query) (t : Completion) :
    (bound g p).pull t = bound g (p.pull (concrete.lift t)) := by
  have e : comp hd (concrete.lift t) = hd := concrete.fst _ _
  rw [bound,Query.all_pull,arrow_pull,Query.pull_pull,e]
  rfl

namespace Core
variable {r : Query → Query → Prop} (c : Core r) {p q t g : Query}
include c

theorem universal (p q : Query) : r p q.all ↔ r (p.pull tl) (q.pull pack) := by
  have h : r p q.all ↔ r ((p.pull tl).meet (challenge q.neg.rank q.all.body)) fail :=
    c.fresh p _ _
  rw [h,challenge_all,← c.negation]
  exact ⟨fun a => c.trans a (c.stable _),fun a => c.trans a (c.twice _)⟩

theorem generalizeAll (h : r (p.pull tl) q) : r p q.all := by
  have k := c.pull h pack
  rw [Query.pull_pull,show comp tl pack = tl from concrete.snd _ _] at k
  exact (c.universal p q).mpr k

theorem atTerm (h : r p q.all) (x : Completion) : r p (q.pull (concrete.plug x)) := by
  have u := c.pull ((c.universal _ _).mp h) (concrete.plug x)
  have one : comp tl (concrete.plug x) = I := concrete.snd _ _
  have two : comp pack (concrete.plug x) = concrete.plug x := by
    change concrete.dot (concrete.push hd tl) (concrete.push x I) = concrete.push x I
    rw [concrete.push_dot,concrete.hd_push,concrete.tl_push]
  rwa [Query.pull_pull,one,pull_id,Query.pull_pull,two] at u

theorem limit (p g q : Query) :
    r p (bound g q) ↔ r ((p.pull tl).meet (g.pull hd)) (q.pull pack) := by
  rw [bound,c.universal,arrow_pull,Query.pull_pull,
    show comp hd pack = hd from concrete.fst _ _,c.residuate]

theorem generalizeBound (h : r ((g.pull hd).meet (p.pull tl)) q) : r p (bound g q) :=
  c.generalizeAll (c.introArrow (c.exchange h))

theorem specializeBound (h : r p (bound g q)) {x : Completion} (a : r p (g.pull x)) :
    r p (q.pull (concrete.plug x)) := by
  have k := c.atTerm h x
  rw [arrow_pull,Query.pull_pull,show comp hd (concrete.plug x) = x from concrete.fst _ _] at k
  exact c.useArrow k a

theorem distribute (h : r p (bound g (arrow q t))) (k : r p (bound g q)) :
    r p (bound g t) := by
  rw [c.limit,arrow_pull] at h
  exact (c.limit _ _ _).mpr (c.useArrow h ((c.limit _ _ _).mp k))

theorem vacuous (h : r p q) (g : Query) : r p (bound g (q.pull tl)) :=
  c.generalizeBound (c.trans (c.right _ _) (c.pull h tl))

end Core

end Hstar.Observation.Completion.Reflection.Small
