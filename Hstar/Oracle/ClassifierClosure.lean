module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Semantic
public import Hstar.Oracle.PositiveInductive
public import Hstar.Oracle.PowerMeet
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.PowerBridge

/-! # Classifiers as principal closures and induction by seeded iteration -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open PosInd

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "J" => embed (Algebra.denote Term.j)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)

theorem principal_apply_bot (x : Completion) : app (app J x) BOT = x := by
  rw [j_apply, sup_eq_left.mpr (embed_bot_le _)]

theorem principal_closed (x : Completion) : app V (app J x) = app J x := by
  apply closure_of_extensive
  · intro y; rw [j_apply]; exact le_sup_right
  · intro y; rw [j_apply, j_apply, ← sup_assoc, sup_idem]

theorem principal_le_iff {c : Completion} (h : app V c = c) (x : Completion) :
    app J x ≤ c ↔ x ≤ app c BOT := by
  constructor
  · intro hx
    exact (principal_apply_bot x).ge.trans (app_mono hx le_rfl)
  · intro hx
    apply le_of_app_le
    intro y
    rw [j_apply]
    exact sup_le (hx.trans (app_mono le_rfl (embed_bot_le _))) (extensive h y)

theorem principal_comp (x y : Completion) :
    comp (app J x) (app J y) = app J (x ⊔ y) := by
  apply ext_app
  intro z
  rw [comp_apply, j_apply, j_apply, j_apply, sup_assoc]

theorem principal_intersection (x y : Completion) :
    app (app P (app J x)) (app J y) = app J (x ⊔ y) := by
  have e : app J x ⊔ app J y = app J (x ⊔ y) := by
    apply ext_app
    intro z
    rw [sup_app, j_apply, j_apply, j_apply, sup_sup_sup_comm, sup_idem]
  rw [intersection_apply, e, principal_closed]

variable {α : Type} (T : DiscreteTestable α)

/-- The empty classifier retains the error behavior on invalid inputs. -/
def tableOf (p : α → Prop) : Completion :=
  app (embed (classifyEnum T)) (domStates T.toTestable p)

theorem tableOf_le_iff (p q : α → Prop) : tableOf T p ≤ tableOf T q ↔ ∀ x, p x → q x :=
  ((classifies_domStates T p).le_iff (classifies_domStates T q)).symm

theorem principal_table_le_iff (p q : α → Prop) :
    app J (tableOf T p) ≤ app J (tableOf T q) ↔ ∀ x, p x → q x := by
  rw [principal_le_iff (principal_closed _), principal_apply_bot, tableOf_le_iff]

/-- The best classifier under an arbitrary bound containing the empty table. -/
theorem tableOf_atoms {w : Completion} (he : tableOf T (fun _ => False) ≤ w)
    (p : α → Prop) :
    tableOf T p ≤ w ↔ ∀ a, p a → tableOf T (fun b => b = a) ≤ w := by
  constructor
  · intro hp a ha
    exact ((tableOf_le_iff T _ _).mpr (by rintro b rfl; exact ha)).trans hp
  · intro h
    have point (x : Behavior) : app (tableOf T p) (embed x) ≤ app w (embed x) := by
      have hp := classifies_domStates T p
      have h0 := classifies_domStates T (fun _ => False)
      unfold tableOf at *
      rcases testable_cases T.toTestable x with hb | ⟨a, hv, hc⟩ | ht
      · rw [hp.bot x hb]
        exact embed_bot_le _
      · rw [hp.valid x a hv hc]
        by_cases ha : p a
        · have hi := app_mono (h a ha) (le_refl (embed x))
          rw [(classifies_domStates T _).valid x a hv hc, ite_eq_left rfl] at hi
          rw [ite_eq_left ha]
          exact hi
        rw [ite_eq_right ha]
        exact embed_bot_le _
      · rw [hp.top x ht, ← h0.top x ht]
        exact app_mono he le_rfl
    apply le_of_app_le
    intro y
    refine iSup_le fun u => iSup_le fun v => ?_
    exact (embed_app_le u.property (le_refl (embed v.val))).trans
      ((point v.val).trans (app_mono le_rfl v.property))

/-- Action on classifiers alone suffices. There is no hypothesis on the rest
of the completed domain, including intermediate pre-fixed bounds. -/
theorem lfpClass_eq_closure (Φ : (α → Prop) → α → Prop) (f : Completion)
    (act : ∀ p, app f (tableOf T p) = tableOf T (Φ p)) :
    lfpClass T Φ = app (app V f) (tableOf T (fun _ => False)) := by
  have mono : Monotone Φ := by
    intro p q hp
    refine (tableOf_le_iff T (Φ p) (Φ q)).mp ?_
    rw [← act, ← act]
    exact app_mono le_rfl ((tableOf_le_iff T _ _).mpr hp)
  let w := app (app V f) (tableOf T (fun _ => False))
  have h0 : tableOf T (fun _ => False) ≤ w := le_closure _ _
  let q := fun a => tableOf T (fun b => b = a) ≤ w
  have hq : tableOf T q ≤ w := (tableOf_atoms T h0 q).mpr (fun _ h => h)
  have hc : tableOf T (Φ q) ≤ w := by
    rw [← act]
    exact (app_mono le_rfl hq).trans (map_closure_le _ _)
  have pref : ∀ a, Φ q a → q a := (tableOf_atoms T h0 (Φ q)).mp hc
  have eq : lfpClass T Φ = tableOf T (lfpProp Φ) :=
    (classifies_lfpClass T Φ).unique (classifies_domStates T _)
  rw [eq]
  refine le_antisymm (((tableOf_le_iff T _ _).mpr (lfpProp_induct pref)).trans hq)
    (closure_le ((tableOf_le_iff T _ _).mpr (fun _ h => h.elim)) ?_)
  rw [act, tableOf_le_iff]
  exact lfpProp_closed mono

/-- With a nonempty or empty set of seeds, a single closure performs all stages.
The seed need only be adjoined once. -/
theorem lfpClass_seed (b : α → Prop) (Φ : (α → Prop) → α → Prop) (f : Completion)
    (act : ∀ p, app f (tableOf T p) = tableOf T (Φ p)) :
    lfpClass T (fun p a => b a ∨ Φ p a) = app (app V f) (tableOf T b) := by
  let g := app K (tableOf T b) ⊔ f
  have step (x) : app g x = tableOf T b ⊔ app f x := by
    unfold g
    rw [sup_app, k_apply]
  have h (p) : app g (tableOf T p) = tableOf T (fun a => b a ∨ Φ p a) := by
    rw [step, act]
    exact ((classifies_domStates T b).sup (classifies_domStates T (Φ p))).unique
      (classifies_domStates T _)
  rw [lfpClass_eq_closure T _ g h]
  have hg := map_closure_le g (tableOf T (fun _ => False))
  rw [step, sup_le_iff] at hg
  apply le_antisymm _ (closure_le hg.1 hg.2)
  apply closure_le
  · exact ((tableOf_le_iff T _ b).mpr (fun _ h => h.elim)).trans (le_closure _ _)
  rw [step]
  exact sup_le (le_closure _ _) (map_closure_le _ _)

/-- The forward image of a relation on classifiers, by composition. -/
def forwardMap (r : Completion) : Completion :=
  comp (embed (classifyEnum T))
    (comp (comp (boxMask T.cast (embed T.testOn)) (bindC r))
      (app (app (embed (Algebra.denote Term.c)) (embed (boxMaskProg T.cast)))
        (allBoxes T.toTestable)))

theorem lfpClass_reach (b : α → Prop) {R : α → α → Prop} {r : Completion}
    (hr : RepresentsTrans₂ T.toTestable T.toTestable R r) :
    lfpClass T (fun p y => b y ∨ ∃ x, p x ∧ R y x) =
      app (app V (forwardMap T r)) (tableOf T b) := by
  refine lfpClass_seed T b (fun p y => ∃ x, p x ∧ R y x) _ ?_
  intro p
  rw [forwardMap, comp_apply, comp_apply, tran_apply]
  exact (classifies_diamondOp_unmasked (classifies_domStates T p) hr).unique
    (classifies_domStates T _)

private theorem app_chain (f : Completion) (x : ℕ → Completion) (hx : Monotone x)
    (z : Completion) (hz : ∀ n, app f (x n) ≤ z) : app f (⨆ n, x n) ≤ z := by
  let u := {b : Behavior // ∃ n, embed b ≤ x n}
  have hu : Nonempty u := ⟨⟨⊥, 0, embed_bot_le _⟩⟩
  have hd : Directed (· ≤ ·) (fun b : u => b.val) := by
    rintro ⟨a, i, ha⟩ ⟨b, j, hb⟩
    refine ⟨⟨a ⊔ b, max i j, ?_⟩, le_sup_left, le_sup_right⟩
    rw [embed_sup]
    exact sup_le (ha.trans (hx (le_max_left _ _))) (hb.trans (hx (le_max_right _ _)))
  have h : (⨆ n, x n) ≤ ⨆ b : u, embed b.val := by
    refine iSup_le fun n => (iSup_embed_below (x n)).ge.trans ?_
    exact iSup_le fun b => le_iSup_of_le ⟨b.val, n, b.property⟩ le_rfl
  refine (app_mono le_rfl h).trans ?_
  rw [app_directed_embed f hd]
  refine iSup_le fun b => ?_
  obtain ⟨n, hn⟩ := b.property
  exact (app_mono le_rfl hn).trans (hz n)

/-- Even this positive operator cannot be a single completed action on classifiers. -/
theorem no_table_forall (f : Completion) :
    ¬ ∀ p : ℕ → Prop, app f (tableOf DiscreteTestable.nat p) =
      tableOf DiscreteTestable.nat (fun _ => ∀ n, p n) := by
  intro act
  let t := DiscreteTestable.nat
  let x := fun n : ℕ => tableOf t (fun i => i < n)
  have hx : Monotone x := fun _ _ h =>
    (tableOf_le_iff t _ _).mpr (fun _ hi => lt_of_lt_of_le hi h)
  have he : tableOf t (fun _ => False) ≤ ⨆ n, x n :=
    le_iSup_of_le 0 ((tableOf_le_iff t _ _).mpr (fun _ h => h.elim))
  have hu : tableOf t (fun _ => True) ≤ ⨆ n, x n := by
    apply (tableOf_atoms t he _).mpr
    intro a _
    exact le_iSup_of_le (a+1) ((tableOf_le_iff t _ _).mpr (by rintro i rfl; exact Nat.lt_succ_self _))
  have h : app f (tableOf t (fun _ => True)) ≤ tableOf t (fun _ => False) := by
    refine (app_mono le_rfl hu).trans (app_chain f x hx _ ?_)
    intro n
    unfold x t
    rw [act, tableOf_le_iff]
    exact fun _ h => Nat.lt_irrefl n (h n)
  unfold t at h
  rw [act, tableOf_le_iff] at h
  exact h 0 (fun _ => trivial)

end Hstar.Observation.Completion

namespace Hstar.Power
open Base Observation Completion

/-- Eliminate a second-order intersection when its generating operator acts
on numerical classifiers by application of a single completed value. -/
theorem least_section_closure {Γ : Ctx} (ρ : Env Γ) (g : Operator Γ) (f : Completion)
    (act : ∀ p, app f (tableOf DiscreteTestable.nat p) =
      tableOf DiscreteTestable.nat (eval (push (s := sets) ρ p) g)) :
    sectionClass ρ (extn (least g)) =
      app (app (embed (Algebra.denote Term.closure)) f)
        (tableOf DiscreteTestable.nat (fun _ => False)) := by
  rw [least_section]
  exact lfpClass_eq_closure _ _ _ act

end Hstar.Power
