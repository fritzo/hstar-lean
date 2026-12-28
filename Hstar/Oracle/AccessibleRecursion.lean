module

public import Hstar.Oracle.RestrictedRecursion
public import Hstar.Oracle.NatGuard
import Hstar.Oracle.CompletedOrder

/-! # Comparison queries certify restricted recursion at Scott numerals

A total Boolean presentation supplies both a call filter and the comparison
query. Only the selected root needs to be accessible.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Restricted

open ClosedLambda Reach QLess QLess.Trees
open PartrecCompiler (num)
open TestingLogic.Testable (natTest natType)
open Plotkin (idB id_app)
local notation "ap" => Behavior.app

/-- Test both inputs before consulting the Boolean edge program, parent first. -/
def mask : Behavior :=
  lam3 (cst natTest ⋆ (cst natType ⋆ v0) ⋆
    (cst natTest ⋆ (cst natType ⋆ v1) ⋆
      (v2 ⋆ (cst natType ⋆ v0) ⋆ (cst natType ⋆ v1) ⋆ cst idB ⋆ cst ⊥)))

def filterCalls (e : Behavior) := embed (ap mask e)

theorem mask_apply (e y x : Behavior) :
    ap (ap (ap mask e) y) x = ap (valid x) (ap (valid y)
      (ap (ap (ap (ap e (code x)) (code y)) idB) ⊥)) := by
  unfold mask valid code
  beta

variable {e : Behavior} {child : Nat → Nat → Prop} {s a : Completion}

private theorem active_child (he : ComputesChild e child) {x y : Behavior} {n : Nat}
    (hv : valid x = idB) (hn : code x = num n) (h : Edge (filterCalls e) s y x) :
    ∃ i, valid y = idB ∧ code y = num i ∧ child i n := by
  have hr := h.2
  unfold Sensitive filterCalls at hr
  rw [app_embed, app_embed, mask_apply, hv, id_app, hn] at hr
  rcases cases_code y with hb | ⟨i, hi, hy⟩ | ht
  · simp only [hb, Behavior.bot_apply, bot_apply, ne_eq, not_true_eq_false] at hr
  · refine ⟨i, hi, hy, ?_⟩
    by_contra hc
    rw [hi, id_app, hy, he, ite_eq_right hc, Behavior.falseSelector_apply] at hr
    exact hr (by rw [bot_apply, bot_apply])
  · simp only [ht, Behavior.top_apply, top_apply, ne_eq, not_true_eq_false] at hr

theorem accessible (he : ComputesChild e child) {n : Nat} (h : Acc child n)
    {x : Behavior} (hv : valid x = idB) (hn : code x = num n) :
    Acc (Edge (filterCalls e) s) x := by
  induction h generalizing x with
  | intro n _ ih =>
    constructor
    intro y hy
    obtain ⟨i, hi, hm, hc⟩ := active_child he hv hn hy
    exact ih i hc hi hm

theorem wellFounded_filter (he : ComputesChild e child) (hw : WellFounded child) :
    WellFounded (Edge (filterCalls e) s) := by
  constructor
  intro x
  rcases cases_code x with hb | ⟨n, hi, hn⟩ | ht
  · constructor
    intro y hy
    have hr := hy.2
    unfold Sensitive filterCalls at hr
    rw [app_embed, app_embed, mask_apply, hb, Behavior.bot_apply, bot_apply, bot_apply] at hr
    exact (hr rfl).elim
  · exact accessible he (hw.apply n) hi hn
  · constructor
    intro y hy
    have hr := hy.2
    unfold Sensitive filterCalls at hr
    rw [app_embed, app_embed, mask_apply, ht, Behavior.top_apply, top_apply, top_apply] at hr
    exact (hr rfl).elim

theorem le_fix_of_query (he : ComputesChild e child) {n : Nat}
    (hq : query e n ∈ qlessTable) (h : a ≤ app (op (filterCalls e) s) a) :
    app a (embed (num n)) ≤ app (fix (filterCalls e) s) (embed (num n)) :=
  le_fix_at (accessible he ((query_mem_qlessTable_iff he n).mp hq) (valid_num n) (code_num n)) h

local notation "G" => embed natGuard

private theorem table_code (e : Behavior) (f : Completion) {x : Behavior} {n : Nat}
    (hv : valid x = idB) (hn : code x = num n) :
    table (filterCalls e) f (embed x) = table (filterCalls e) f (embed (num n)) := by
  apply le_antisymm <;> apply pure_ext <;> intro y <;>
    rw [table_apply, table_apply] <;> unfold filterCalls <;>
    simp only [app_embed, mask_apply, hv, hn, valid_num, code_num, le_refl]

/-- Moving the input guard into the step keeps the intermediate fixed point guarded. -/
theorem guard_op (e : Behavior) (s f : Completion) :
    app G (app (op (filterCalls e) s) f) = app (op (filterCalls e) (app G s)) f := by
  have he (x : Behavior) :
      app (app G (app (op (filterCalls e) s) f)) (embed x) =
      app (app (op (filterCalls e) (app G s)) f) (embed x) := by
    rw [natGuard_apply, op_apply, op_apply, natGuard_apply]
    rcases cases_code x with hb | ⟨n, hi, hn⟩ | ht
    · rw [hb, bot_apply, bot_apply, bot_apply]
    · rw [hi, identity_apply, identity_apply, hn, table_code e f hi hn]
    · rw [ht, top_apply, top_apply, top_apply]
  exact le_antisymm (pure_ext fun x => (he x).le) (pure_ext fun x => (he x).ge)

theorem guarded_fix_le {b : Completion}
    (h : app G (app (op (filterCalls e) s) (app G b)) ≤ app G b) :
    fix (filterCalls e) (app G s) ≤ app G b := by
  rw [guard_op] at h
  exact fix_le h

theorem guarded_le_fix (he : ComputesChild e child) (hw : WellFounded child)
    (h : app G a ≤ app G (app (op (filterCalls e) s) (app G a))) :
    app G a ≤ fix (filterCalls e) (app G s) := by
  rw [guard_op] at h
  exact le_fix (wellFounded_filter he hw) h

end Hstar.Observation.Completion.Restricted
