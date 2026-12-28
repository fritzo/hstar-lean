module

public import Hstar.Church.TreeRepair
public import Hstar.Oracle.Induction
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.CallbackObservations

/-! # Testing universal induction at the polymorphic Church type -/

@[expose] public noncomputable section

namespace Hstar.ChurchNumeral
open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "V" => (Algebra.denote Term.closure : Behavior)

/-- An identity step at bottom detects every occurrence of the error leaf,
including ones under successors and internal joins. -/
theorem Tree.test (t : Tree) :
    t.value I ⊥ = TOP ∨ ∀ f x, t.value f x ≤ app (closure f) x := by
  induction t with
  | zero => exact .inr fun f x => le_closure f x
  | bot => exact .inr fun f x => by rw [value_bot]; exact _root_.bot_le
  | top => exact .inl (value_top _ _)
  | succ t ih =>
    rw [value_succ, Observation.Behavior.identity_apply]
    exact ih.imp_right fun h f x => (app_mono le_rfl (h f x)).trans (map_closure_le _ _)
  | join a b ha hb =>
    rw [value_join]
    rcases ha with h | h
    · exact .inl (le_antisymm _root_.le_top (h ▸ le_sup_left))
    rcases hb with k | k
    · exact .inl (le_antisymm _root_.le_top (k ▸ le_sup_right))
    exact .inr fun f x => sup_le (h f x) (k f x)

theorem covered_le_V {c : Behavior} (hc : TreeCover c) (h : app (app c I) ⊥ ≠ TOP) :
    c ≤ V := by
  apply le_of_context_ne_bot
  intro q hq
  obtain ⟨t,ht,ho⟩ := hc q hq
  have htv : t.term.denote Fin.elim0 ≤ V := by
    rcases t.test with e | e
    · exfalso
      apply h
      have ht' := app_mono (app_mono ht (le_refl I)) (le_refl (⊥ : Behavior))
      rw [Tree.term_apply] at ht'
      exact le_antisymm _root_.le_top (e ▸ ht')
    apply Algebra.le_of_app_le
    intro f
    apply Algebra.le_of_app_le
    intro x
    change app (app (t.term.denote Fin.elim0) f) x ≤ _
    rw [Tree.term_apply]
    exact e f x
  exact fun he => ho (le_antisymm ((q.act_mono htv).trans_eq he) _root_.bot_le)

theorem raw_V : app raw V = V := by
  refine le_antisymm (covered_le_V (treeOutputCover V) ?_) (Hereditary.raw_extensive _ _)
  have hz : applyList (app raw V) [I, ⊥] ≤ ⊥ := by
    apply (raw_head_le_iff V _ _).mpr
    intro r s hrs
    change app (app (app (Hereditary.action typeCode r s).1 V) I) ⊥ ≤ ⊥
    rw [transport_apply]
    have e := (Algebra.admissible_iff _ _).mp hrs ⊥
    refine (app_mono le_rfl (closure_le _ le_rfl ?_)).trans e
    rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply, Observation.Behavior.identity_apply]
    exact app_mono le_rfl e
  exact fun h => Behavior.bot_ne_top ((le_antisymm hz _root_.bot_le).symm.trans h)

end Hstar.ChurchNumeral

namespace Hstar.Observation.Completion.Church
open ChurchNumeral

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "N" => embed raw

theorem cast_V : app N V = V := by rw [app_embed, raw_V]

theorem extensive (c : Completion) : c ≤ app N c := by
  approximate_completion
  exact Hereditary.raw_extensive typeCode _

/-- The cast is evaluated first. A test on an uncast program is insufficient. -/
theorem test_eq (c : Completion) :
    app (app (app N c) I) BOT = app (annihilator V) c := by
  by_cases hc : c ≤ V
  · rw [annihilator_apply_of_le hc]
    have ht := (app_mono le_rfl hc).trans_eq cast_V
    refine le_antisymm (le_trans (app_mono (app_mono ht le_rfl) le_rfl) ?_) (embed_bot_le _)
    exact closure_le le_rfl (identity_apply _).le
  rw [annihilator_apply_of_not_le hc]
  refine le_antisymm (le_embed_top _) ?_
  by_contra hn
  apply hc
  refine (extensive c).trans ?_
  rw [app_right]
  refine iSup_le fun b => (embed_le_iff _ _).mpr (covered_le_V (treeOutputCover _) ?_)
  intro he
  apply hn
  rw [← he, ← app_embed, ← app_embed, ← app_embed]
  exact app_mono (app_mono (app_mono le_rfl b.property) le_rfl) le_rfl

theorem test_iff (c : Completion) :
    app (app (app N c) I) BOT = BOT ↔ c ≤ V := by
  rw [test_eq, annihilator_apply_eq_bot]

theorem induction_iff (c : Completion) :
    app (app (app N c) I) BOT = BOT ↔
      ∀ f x, app f x ≤ x → app (app c f) x ≤ x := by
  rw [test_iff]
  constructor
  · intro h f x hx
    exact (app_mono (app_mono h le_rfl) le_rfl).trans_eq (closure_fixed hx)
  intro h
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  exact (app_mono le_rfl (le_closure f x)).trans (h f _ (map_closure_le f x))

theorem cast_fixed (c : Completion) : app N (app N c) = app N c := by
  approximate_completion
  exact ChurchNumeral.raw_fixes_of_treeCover (treeOutputCover _)

theorem cast_le_iff (c : Completion) : app N c ≤ V ↔ c ≤ V :=
  ⟨(extensive c).trans, fun h => (app_mono le_rfl h).trans_eq cast_V⟩

theorem greatest : IsGreatest {c : Completion | app N c = c ∧ app (app c I) BOT = BOT} V := by
  refine ⟨⟨cast_V,closure_fixed (identity_apply BOT).le⟩, ?_⟩
  intro c hc
  exact (test_iff c).mp (by rw [hc.1, hc.2])

theorem V_bot (f : Completion) : app (app V f) BOT = app Y f := by
  have e : app Y f = app f (app Y f) := by
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  exact le_antisymm (closure_le (embed_bot_le _) e.ge) (Y_le (map_closure_le _ _))

theorem const_le_V (f : Completion) : comp K f ≤ V ↔ f ≤ Y := by
  constructor
  · intro h
    apply le_of_app_le
    intro a
    have hi := app_mono (app_mono h (le_refl a)) (le_refl BOT)
    rwa [comp_apply, k_apply, V_bot] at hi
  intro h
  apply le_of_app_le
  intro a
  apply le_of_app_le
  intro x
  rw [comp_apply, k_apply]
  exact (app_mono h le_rfl).trans ((V_bot a).ge.trans (app_mono le_rfl (embed_bot_le _)))

theorem test_Y (f : Completion) :
    app (app (app N (comp K f)) I) BOT = app (annihilator Y) f := by
  rw [test_eq]
  by_cases h : f ≤ Y
  · rw [annihilator_apply_of_le ((const_le_V f).mpr h), annihilator_apply_of_le h]
  rw [annihilator_apply_of_not_le (mt (const_le_V f).mp h), annihilator_apply_of_not_le h]

/-- The untyped test without the cast accepts a spurious iterator. -/
theorem uncast_counterexample :
    ∃ c, app (app c I) BOT = BOT ∧ ¬ c ≤ V := by
  let f := app K I
  have hi : app I BOT = BOT := identity_apply _
  let c := comp K (comp (app (app (embed (Algebra.denote Term.c)) I) TOP)
    (app (app (embed (Algebra.denote Term.c)) I) BOT))
  refine ⟨c, by simp only [c, comp_apply, tran_apply, k_apply, identity_apply, bot_apply], ?_⟩
  intro h
  have bad := (app_mono (app_mono h (le_refl f)) (le_refl BOT)).trans
    (closure_le (embed_bot_le I) (k_apply I I).le)
  simp only [c, f, comp_apply, tran_apply, k_apply, identity_apply] at bad
  have e := (app_mono bad (le_refl BOT)).trans_eq hi
  rw [top_apply] at e
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) e))

end Hstar.Observation.Completion.Church
