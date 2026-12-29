module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TablePrograms
import Hstar.Oracle.QueryPrograms

/-! # A universal binder at positive rank costs no extra levels

A challenge already has a universally quantified coordinate. Pair it
with the new input. To restrict the binder to generated data, include a
selector and guard the old query with one rank-zero equation.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Query
open Shallow Generation
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop}

def mergeInput (f : Completion) :=
  app Horn.curryConsumer (app (app S (comp f (concrete.push (comp hd tl) hd))) (comp tl tl))

theorem mergeInput_at (f x w : Completion) :
    app (app (mergeInput f) x) w = app (app f (pair (app hd w) x)) (app tl w) := by
  rw [mergeInput, Horn.curry_at, subs_apply, comp_apply, push_at, comp_apply, tl_pair,
    hd_pair, comp_apply, tl_pair]

def fused (p : Query) : Query :=
  ⟨p.rank - 1 + 1,mergeInput (p.atRank (p.rank - 1 + 1))⟩

theorem fused_at (p : Query) (x : Completion) :
    p.fused.Accepts x ↔ ∀ y, p.Accepts (pair y x) := by
  have lift := p.atRank_iff (m := p.rank - 1 + 1) (by omega)
  simp only [fused, Accepts, holds_step, mergeInput_at]
  simp only [holds_step] at lift
  constructor
  · intro h y
    apply (lift _).mp
    intro u
    specialize h (pair y u)
    rwa [hd_pair, tl_pair] at h
  exact fun h w => (lift _).mpr (h _) _

theorem fused_mem (m : ClosedPrograms M) {p : Query} (hp : M p.body) :
    M p.fused.body := by
  have c : M Horn.curryConsumer :=
    m.ap (m.ap (m.finite _) (m.compose (m.finite _) (m.finite _))) (m.finite _)
  exact m.ap c (m.ap (m.ap (m.finite _) (m.compose (m.atRank_mem _ hp)
    (m.push (m.compose m.hd m.tl) m.hd))) (m.compose m.tl m.tl))

/-- The input consists of a datum and its selector, followed by the environment. -/
def guarded (p : Query) (e : Completion) :=
  let v := comp hd hd
  let sel := comp tl hd
  let check := eq (comp (app C (guard e)) sel) (comp box v)
  (check.imp (p.pull (concrete.push v tl))).fused

theorem guarded_at (p : Query) {D : Completion → Prop} {e : Completion}
    (he : Enumerates D e) (hs : Selectable D) (x : Completion) :
    (p.guarded e).Accepts x ↔ ∀ y, D y → p.Accepts (pair y x) := by
  simp only [guarded, fused_at, imp_at, pull_at, eq_at, push_at, comp_apply, hd_pair, tl_pair]
  constructor
  · intro h y hy
    obtain ⟨q,hq⟩ := (select_box_iff he hs y).mpr hy
    specialize h (pair y q)
    rw [hd_pair, tl_pair] at h
    exact h hq
  exact fun h _ hw => h _ ((select_box_iff he hs _).mp ⟨_,hw⟩)

theorem guarded_rank (p : Query) (e : Completion) :
    (p.guarded e).rank = max 1 p.rank := by
  simp only [guarded, fused, imp, pull, eq]
  omega

theorem guarded_mem (m : ClosedPrograms M) {p : Query} {e : Completion}
    (hp : M p.body) (he : M e) : M (p.guarded e).body := by
  have mv : M (comp hd hd) := m.compose m.hd m.hd
  apply fused_mem m
  apply m.imp_mem
  · exact m.push (m.compose (m.ap (m.finite _) (m.ap (m.finite _) he))
      (m.compose m.tl m.hd)) (m.compose m.boxed mv)
  exact m.pull_mem hp (m.push mv m.tl)

/-- Existential quantification via a single exclusion and one negation. -/
def existsInput (p : Query) := (p.pull (concrete.push tl hd)).exclude.neg

theorem existsInput_at (p : Query) (e : Completion) :
    p.existsInput.Accepts e ↔ ∃ q, p.Accepts (pair q e) := by
  simp only [existsInput, neg_at, exclude_at, pull_at, push_at, hd_pair, tl_pair,
    not_forall, not_not]

theorem existsInput_mem (m : ClosedPrograms M) {p : Query} (hp : M p.body) :
    M p.existsInput.body :=
  m.neg_mem (m.exclude_mem (m.pull_mem hp (m.push m.tl m.hd)))

end Hstar.Observation.Completion.Reflection.Query
