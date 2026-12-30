module

public import Hstar.Oracle.RankedData
import Hstar.Oracle.CompletedOrder

/-! # Meaning of the primitive inference rules

One admission premise determines which set witnesses may be requested.
Each request is itself expressed by one ranked query.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete hd_pair tl_pair push_at bin_at)
open Power (Base Ctx)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "S" => embed (Algebra.denote Term.s)

variable {z s k : Completion}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "R" => ranked z s k

def Admits (z s : Completion) (A : Ctx → Query → Type) :=
  ∀ {Γ : Ctx} {p : Query}, A Γ p → ∀ e, Fits z s Γ e →
    ∃ q, ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e))

theorem admits_all (h : Splits z s k) : Admits z s Unrestricted := by
  intro Γ p _ e _
  exact hasKernels_iff.mpr h.selectable.isolated (fun x => p.Accepts (pair x e))

theorem absurd_at (z s k e : Completion) : ¬ (ranked z s k).absurd.Accepts e := by
  change ¬ (Query.eq (app K BOT) (app K TOP)).Accepts e
  rw [Query.eq_at, k_apply, k_apply]
  exact fun h => Behavior.bot_ne_top (embedding.injective h)

theorem arr_at (p q : Query) (e : Completion) :
    ((R).imp p q).Accepts e ↔ (p.Accepts e → q.Accepts e) := Query.imp_at _ _ _

theorem and_at (p q : Query) (e : Completion) :
    ((R).meet p q).Accepts e ↔ (p.Accepts e ∧ q.Accepts e) := Query.meet_at _ _ _

theorem neg_at (p : Query) (e : Completion) :
    ((R).neg p).Accepts e ↔ ¬ p.Accepts e := by
  rw [Language.neg, arr_at]
  exact ⟨fun h a => absurd_at z s k e (h a),fun h a => (h a).elim⟩

theorem mem_at (a p e : Completion) :
    ((R).mem a p).Accepts e ↔ app (app p e) (app a e) = BOT := by
  change (Query.eq (app (app S p) a) (app K BOT)).Accepts e ↔ _
  rw [Query.eq_at, subs_apply, k_apply]

theorem plug_at (q : Query) (a e : Completion) :
    ((R).pull q ((L).plug a)).Accepts e ↔ q.Accepts (pair (app a e) e) := by
  change (q.pull (concrete.push a I)).Accepts e ↔ _
  rw [Query.pull_at, push_at, identity_apply]

theorem collect_at (h : Splits z s k) (p : Query) (e : Completion) :
    ((R).collect p).Accepts e ↔
      ∃ q, ∀ x, Data z s x → (app q x = BOT ↔ p.Accepts (pair x e)) := by
  rw [Language.collect, Language.someArg, neg_at, bind_at h]
  rw [not_forall]
  simp only [Slot, true_implies, neg_at, bind_at h, not_not]
  apply exists_congr
  intro q
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [Language.equiv, and_at, arr_at, arr_at, mem_at]
  have pull (u : Query) (t a : Completion) :
      ((R).pull u t).Accepts a ↔ u.Accepts (app t a) := Query.pull_at _ _ _
  rw [pull]
  simp only [Shallow.Basis.lift, show (L).dot = comp from rfl,
    show (L).hd = concrete.hd from rfl, show (L).tl = concrete.tl from rfl,
    show (L).push = concrete.push from rfl, push_at, comp_apply, hd_pair, tl_pair,
    iff_iff_implies_and_implies]

theorem collect_rank (p : Query) :
    ((R).collect p).rank = p.rank + 7 := by
  simp only [Language.collect, Language.someArg, Language.equiv, Language.neg, Language.mem,
    Membership.zeros, Language.absurd, ranked, Query.imp, Query.meet, Query.all, Query.over,
    Query.exclude, Query.neg, Query.eq, Query.pull]
  omega

theorem induct_at (h : Splits z s k) (p e : Completion) : ((R).inductOn p).Accepts e := by
  have imp (u v : Query) (a : Completion) :
      ((R).imp u v).Accepts a ↔ (u.Accepts a → v.Accepts a) := Query.imp_at _ _ _
  simp only [Language.inductOn, imp, mem_at, bind_at h, Slot]
  change app (app p e) (app (app K z) e) = BOT →
    (∀ x, Data z s x → app (app (comp p concrete.tl) (pair x e))
        (app concrete.hd (pair x e)) = BOT →
      app (app (comp p concrete.tl) (pair x e))
        (app (comp s concrete.hd) (pair x e)) = BOT) →
    ∀ x, Data z s x → app (app (comp p concrete.tl) (pair x e))
      (app concrete.hd (pair x e)) = BOT
  simp only [k_apply, comp_apply, hd_pair, tl_pair]
  rintro base step _ ⟨n,rfl⟩
  induction n with
  | zero => exact base
  | succ n ih => exact step _ ⟨n,rfl⟩ ih

theorem apart_at (h : Splits z s k) (x : Completion) : app s x ≠ z := by
  intro e
  have left := h.inspect_seed BOT TOP
  rw [← e, h.inspect_next, top_apply] at left
  exact Behavior.bot_ne_top (embedding.injective left.symm)

theorem cancel_at (h : Splits z s k) {x y : Completion} (e : app s x = app s y) : x = y := by
  have he := congrArg (app (Splits.inspect k BOT I)) e
  rw [h.inspect_next, h.inspect_next, identity_apply, identity_apply] at he
  exact he

end Hstar.Observation.Completion.Reflection
