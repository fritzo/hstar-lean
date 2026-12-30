module

public import Hstar.Oracle.FreshBinder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.QueryAction

/-! # Packing a sequent into one closed exclusion

No logical syntax or list of assumptions needs to be an input to the
closed judgment. A failure of implication has one shared environment.
Repacking in the universal law cannot simply be omitted.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

def assertion (n : ℕ) (e : Completion) : Query := ⟨n,app K e⟩

theorem assertion_at (n : ℕ) (e x : Completion) :
    (assertion n e).Accepts x ↔ Holds n e := by
  simp only [assertion,Query.Accepts,k_apply]

theorem assertion_iff (n : ℕ) (e : Completion) :
    Implies unit (assertion n e) ↔ Holds n e :=
  ⟨fun h => (assertion_at _ _ _).mp (h e (unit_at e)),
    fun h _ _ => (assertion_at _ _ _).mpr h⟩

theorem arrow_at (p q : Query) (e : Completion) :
    (arrow p q).Accepts e ↔ (p.Accepts e → q.Accepts e) := by
  rw [arrow,Query.neg_at,Query.meet_at,Query.neg_at,not_and,not_not]

theorem bound_at (g p : Query) (e : Completion) :
    (bound g p).Accepts e ↔ ∀ x, g.Accepts x → p.Accepts (pair x e) := by
  simp only [bound,Query.all_at,arrow_at,Query.pull_at,hd_pair]

def counter (p q : Query) := p.meet q.neg

theorem counter_rank (p q : Query) : (counter p q).rank = max p.rank (q.rank + 1) := rfl

theorem single (p q : Query) :
    Implies p q ↔ Holds ((counter p q).rank+1) (counter p q).body := by
  change Implies p q ↔ ∀ x, ¬ (counter p q).Accepts x
  simp only [counter,Query.meet_at,Query.neg_at,not_and,not_not,Implies]

/-- A single closed judgment which can stand for the sequent. -/
def encoded (p q : Query) := assertion ((counter p q).rank+1) (counter p q).body

theorem encoded_iff (p q : Query) : Implies unit (encoded p q) ↔ Implies p q :=
  (assertion_iff _ _).trans (single _ _).symm

theorem repacking_needed :
    ∃ p q, Implies p q.all ∧ ¬ Implies (p.pull tl) q := by
  refine ⟨unit,Query.eq I pack,?_,?_⟩
  · intro e _
    rw [Query.all_at]
    intro t
    rw [Query.eq_at,identity_apply,pack,push_at,hd_pair,tl_pair]
  intro h
  rw [unit_pull] at h
  have bad := h BOT (unit_at _)
  rw [Query.eq_at,identity_apply,pack,push_at] at bad
  have k : app K BOT = BOT := ext_app fun x => by rw [k_apply,bot_apply]
  exact Cut.Sections.const_ne_pair _ _ _ (k.trans bad)

namespace Core

variable {r : Query → Query → Prop} (c : Core r) {p q : Query}
include c

/-- The instance rule returns a refutation on the same environment. -/
theorem eliminate {n : ℕ} {f : Completion} (h : r p ⟨n + 1, f⟩) (t : Completion) :
    r (p.meet ⟨n,app (app (embed (Algebra.denote Term.s)) f) t⟩) fail := by
  have k := c.pull ((c.fresh p n f).mp h) (concrete.plug t)
  have eq : (challenge n f).pull (concrete.plug t) =
      ⟨n,app (app (embed (Algebra.denote Term.s)) f) t⟩ := by
    unfold challenge Query.pull
    apply congrArg (Query.mk _)
    apply ext_app
    intro e
    simp only [comp_apply,subs_apply,Shallow.Basis.plug,
      show concrete.i = I from rfl,push_at,identity_apply,tl_pair,hd_pair]
  rwa [Query.meet_pull,Query.pull_pull,show comp tl (concrete.plug t) = I from concrete.snd _ _,
    pull_id,eq,fail_pull] at k

theorem fold (top : ∀ p, r p unit) (p q : Query) : r unit (encoded p q) ↔ r p q := by
  have a : challenge (counter p q).rank (app K (counter p q).body) = (counter p q).pull hd := by
    unfold challenge Query.pull
    apply congrArg (Query.mk _)
    apply ext_app
    intro e
    simp only [comp_apply,subs_apply,k_apply]
  rw [encoded,assertion,c.fresh,a,unit_pull]
  constructor
  · intro h
    have k := c.pull h (concrete.push I I)
    rw [Query.meet_pull,unit_pull,Query.pull_pull,show comp hd (concrete.push I I) = I from
      concrete.fst _ _,pull_id,fail_pull] at k
    exact c.reductio (c.trans (c.pair (top _) (c.refl _)) k)
  intro h
  have k := c.trans (c.pair (c.right p q.neg) (c.trans (c.left _ _) h)) (c.clash q)
  have u := c.pull k hd
  rw [fail_pull] at u
  exact c.trans (c.right _ _) u

end Core
end Hstar.Observation.Completion.Reflection.Small
