module

public import Hstar.Oracle.FusedQuantifier
public import Hstar.Oracle.LocalReflection
import Hstar.Oracle.CountablePrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.QueryPrograms
import Hstar.Oracle.RankedRules

/-! # Comprehension by retaining one counterexample

To collect a predicate of rank n it suffices to retain witnesses at rank
n+1. Agreement is a positive-rank judgment and absorbs the data binder.
The closed assertion of existence has rank n+3.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop} {z s k e : Completion} {p : Query}

namespace Query

/-- Test the proposed name in slot one against the predicate on its original input. -/
def agreement (p : Query) (a : Completion) :=
  let test := eq (app (app S (comp hd tl)) hd) BOT
  let goal := p.pull (concrete.push hd (comp tl tl))
  ((test.imp goal).meet (goal.imp test)).guarded a

theorem agreement_at (p : Query) {D : Completion → Prop} {a : Completion}
    (ha : Enumerates D a) (hs : Selectable D) (q e : Completion) :
    (p.agreement a).Accepts (pair q e) ↔
      ∀ x, D x → (app q x = BOT ↔ p.Accepts (pair x e)) := by
  simp only [agreement, guarded_at _ ha hs, meet_at, imp_at, eq_at, pull_at, push_at,
    subs_apply, comp_apply, hd_pair, tl_pair, bot_apply, iff_iff_implies_and_implies]

theorem agreement_rank (p : Query) (a : Completion) :
    (p.agreement a).rank = p.rank + 1 := by
  simp only [agreement, guarded_rank, imp, meet, pull, eq]
  omega

theorem agreement_mem (m : ClosedPrograms M) {a : Completion} (hp : M p.body) (ha : M a) :
    M (p.agreement a).body := by
  have ht : M (eq (app (app S (comp hd tl)) hd) BOT).body :=
    m.push (m.ap (m.ap (m.finite _) (m.compose m.hd m.tl)) m.hd) (m.finite _)
  have hg := m.pull_mem hp (m.push m.hd (m.compose m.tl m.tl))
  exact guarded_mem m (m.meet_mem (m.imp_mem ht hg) (m.imp_mem hg ht)) ha

def collectOver (p : Query) (a : Completion) := (p.agreement a).existsInput

theorem collectOver_rank (p : Query) (a : Completion) :
    (p.collectOver a).rank = p.rank + 3 := by
  simp only [collectOver, existsInput, neg, exclude, pull, agreement_rank]

theorem collectOver_at (h : Splits z s k) (p : Query) (e : Completion) :
    (p.collectOver (orbit z s)).Accepts e ↔ ((ranked z s k).collect p).Accepts e := by
  simp only [collectOver, existsInput_at, agreement_at _ (orbit_enumerates z s) h.selectable,
    collect_at h]
  rfl

end Query

theorem reflected_collection (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hp : M p.body) (me : M e) (r : ReflectsAt M (p.rank + 1)) :
    ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e)) := by
  let a := p.agreement (orbit z s)
  have ma : M a.body := Query.agreement_mem m hp (m.enumeration hz hs)
  let f := comp a.body (concrete.push (embed (Algebra.denote Term.identity))
    (app (embed (Algebra.denote Term.k)) e))
  have mf : M f := m.compose ma (m.push (m.finite _) (m.ap (m.finite _) me))
  have spec (q : Completion) : Holds (p.rank+1) (app f q) ↔
      ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e)) := by
    rw [← Query.agreement_rank p (orbit z s)]
    unfold f
    rw [comp_apply, push_at, identity_apply, k_apply]
    exact Query.agreement_at p (orbit_enumerates z s) h.selectable q e
  obtain ⟨q,hq⟩ := hasKernels_iff.mpr h.selectable.isolated (fun x => p.Accepts (pair x e))
  obtain ⟨b,mb,hb⟩ := r f mf ⟨q,(spec q).mpr hq⟩
  exact ⟨b,mb,(spec b).mp hb⟩

/-- Internal comprehension with the same range of quantification at every rank. -/
def InternalCollection (M : Completion → Prop) (z s : Completion) :=
  ∀ (p : Query), M p.body → ∀ e, M e → ∃ q, M q ∧ ∀ x, Data z s x →
    (app q x = BOT ↔ Internal M p.rank (app p.body (pair x e)))

theorem internal_collection (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (a : ∀ n, AccurateAt M n) : InternalCollection M z s := by
  intro p hp e me
  obtain ⟨q,mq,hq⟩ := reflected_collection h m hz hs hp me ((accurate_iff m).mp a _)
  refine ⟨q,mq,fun x hx => (hq x hx).trans ?_⟩
  have mx : M x := by
    obtain ⟨n,rfl⟩ := hx
    induction n with
    | zero => exact hz
    | succ n ih => exact m.ap hs ih
  exact (a _ _ (m.ap hp (m.pairing mx me))).symm

theorem small_collection (h : Splits z s k) (a : ℕ → Completion) :
    ∃ M : Set Completion, M.Countable ∧ ClosedPrograms M ∧ (∀ i, M (a i)) ∧
      M z ∧ M s ∧ M k ∧ (∀ n, AccurateAt M n) ∧ InternalCollection M z s ∧
      ∃ P : Completion → Prop, ¬ ∃ q, M q ∧ ∀ x, Data z s x → (app q x = BOT ↔ P x) := by
  let b : ℕ → Completion
    | 0 => z
    | 1 => s
    | 2 => k
    | n+3 => a n
  obtain ⟨M,hc,m,mb,acc⟩ := small_reflecting b
  exact ⟨M,hc,m,fun i => mb (i+3),mb 0,mb 1,mb 2,acc,internal_collection h m
    (mb 0) (mb 1) acc,omitted_set h hc m⟩

end Hstar.Observation.Completion.Reflection
