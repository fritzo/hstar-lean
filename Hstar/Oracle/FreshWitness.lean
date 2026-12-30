module

public import Hstar.Oracle.FreshEquality
import Hstar.Oracle.QueryAction

/-! # Non-uniform existence as a Horn rule

A test on a witness and an environment covers the environments if
a conclusion independent of the witness may forget the test. In the
calculus this is equivalent to a closed existence assertion. In the
completion it means every environment admits at least one witness.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

def existsArg (a : Query) := a.neg.all.neg

/-- A rule with one premise and one conclusion. The test sees an
actual pair. The conclusion only sees its second field. -/
def Covers (r : Query → Query → Prop) (a : Query) :=
  ∀ p : Query, r (a.pull pack) (p.pull tl) → r unit p

variable {r : Query → Query → Prop} {p q a : Query}

theorem Core.witness (c : Core r) (a : Query) :
    r (a.pull pack) ((existsArg a).pull tl) := by
  rw [existsArg,neg_pull,c.negation]
  have k := (c.universal _ _).mp (c.refl a.neg.all)
  rw [neg_pull] at k
  exact c.trans (c.pair (c.trans (c.right _ _) k) (c.left _ _)) (c.clash _)

theorem Core.forget (c : Core r) (h : r (a.pull pack) (p.pull tl)) :
    r (existsArg a) p := by
  have k := c.contra h
  rw [← neg_pull,← neg_pull,← c.universal] at k
  exact c.trans (c.contra k) (c.stable _)

theorem covers_iff (c : Core r) (a : Query) : Covers r a ↔ r unit (existsArg a) :=
  ⟨fun h => h _ (c.witness a), fun h _ e => c.trans h (c.forget e)⟩

theorem exists_at (a : Query) (e : Completion) :
    (existsArg a).Accepts e ↔ ∃ x, a.Accepts (pair x e) := by
  simp only [existsArg,Query.neg_at,Query.all_at,not_forall,not_not]

theorem covers_model (a : Query) :
    Covers Implies a ↔ ∀ e, ∃ x, a.Accepts (pair x e) := by
  rw [covers_iff model]
  exact ⟨fun h e => (exists_at _ _).mp (h _ (unit_at e)),
    fun h e _ => (exists_at _ _).mpr (h e)⟩

/-- No tests at all pass. A rule retaining an already existing witness
is vacuous in this example, while the rule of coverage fails. -/
theorem empty_not_covered : ¬ Covers Implies fail := by
  rw [covers_model]
  intro h
  obtain ⟨_,k⟩ := h concrete.i
  exact fail_at _ k

theorem covers_section (c : Logic r) {x : Completion} (h : r unit (a.pull (concrete.plug x))) :
    Covers r a := by
  intro p hp
  have k := c.pull hp (concrete.plug x)
  have one : comp tl (concrete.plug x) = concrete.i := concrete.snd _ _
  have two : comp pack (concrete.plug x) = concrete.plug x := by
    change comp (concrete.push hd tl) (concrete.push x concrete.i) = _
    rw [push_comp,hd_push,tl_push]
    rfl
  rw [Query.pull_pull,Query.pull_pull,one,two] at k
  change r _ (p.pull (embed (Algebra.denote Term.identity))) at k
  rw [pull_id] at k
  exact c.trans h k

/-- A witness can now be reused in an arbitrary stronger context. -/
theorem Covers.inContext (h : Covers r a) (c : Logic r)
    (k : r ((a.pull pack).meet (p.pull tl)) (q.pull tl)) : r p q := by
  have u := c.introArrow k
  rw [← arrow_pull] at u
  exact c.useArrow (c.trans (c.truth p) (h _ u)) (c.refl p)

end Hstar.Observation.Completion.Reflection.Small
