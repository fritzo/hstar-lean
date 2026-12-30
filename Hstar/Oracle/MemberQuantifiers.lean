module

public import Hstar.Oracle.MemberScan
import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedOrder

/-! # Positive existential and universal tests on finite insertion trees
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation Generation.Trees DataPrograms
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} {A : DataPrograms α}

/-- Select identity for truth and bottom for falsity. -/
def Signals (a : Completion) (P : Prop) := (P → a = I) ∧ (¬ P → a = BOT)

namespace Signals
variable {a b : Completion} {P Q : Prop}

theorem yes : Signals I True := ⟨fun _ => rfl,fun n => (n trivial).elim⟩

theorem no : Signals BOT False := ⟨False.elim,fun _ => rfl⟩

theorem congr (h : Signals a P) (e : P ↔ Q) : Signals a Q := propext e ▸ h

theorem and (h : Signals a P) (k : Signals b Q) : Signals (app a b) (P ∧ Q) := by
  by_cases p : P
  · rw [h.1 p,identity_apply]
    exact k.congr (and_iff_right p).symm
  rw [h.2 p,bot_apply]
  exact no.congr (iff_false_intro fun x => p x.1).symm

theorem or (h : Signals a P) (k : Signals b Q) : Signals (a ⊔ b) (P ∨ Q) := by
  by_cases p : P
  · rw [h.1 p,sup_eq_left.mpr (show b ≤ I by
      by_cases q : Q
      · exact (k.1 q).le
      exact (k.2 q).le.trans (embed_bot_le _))]
    exact yes.congr (iff_true_intro (.inl p)).symm
  rw [h.2 p,sup_eq_right.mpr (embed_bot_le _)]
  exact k.congr (or_iff_right p).symm

end Signals

/-- Like scan, with application in place of join and identity at leaves. -/
def every := comp Y (comp (app B (app dispatch (app K I))) (comp C (app B B)))

theorem unfold_every (p : Completion) :
    app every p = casesOf (app K I) (app (app C (comp B p)) (app every p)) := by
  rw [every,comp_apply,comp_apply,comp_apply]
  conv_lhs => rw [UniqueFix.unfold]
  change app (comp (app dispatch (app K I)) (app C (comp B p))) _ = _
  rw [comp_apply,dispatch_at]

theorem every_empty (p : Completion) (i : α) :
    app (app every p) (empty A i).val = I := by
  rw [unfold_every,empty,cases_leaf,k_apply]

theorem every_add (p : Completion) (x y : A.Nodes) :
    app (app every p) (add x y).val = app (app p x.val) (app (app every p) y.val) := by
  conv_lhs => rw [unfold_every]
  rw [add,cases_fork,tran_apply,comp_apply]
  exact comp_apply _ _ _

variable {p : Completion} {P : A.Nodes → Prop}

theorem some_signal (x : A.Nodes) (h : ∀ y, Child x y → Signals (app p y.val) (P y)) :
    Signals (app (app scan p) x.val) (∃ y, Child x y ∧ P y) := by
  induction x using Insertion.induction with
  | e i =>
    rw [scan_empty]
    exact Signals.no.congr (by simp [child_empty])
  | a x y _ ih =>
    rw [scan_add]
    apply ((h x ((child_add _ _ _).mpr (.inl rfl))).or
      (ih fun z e => h z ((child_add _ _ _).mpr (.inr e)))).congr
    simp [child_add,or_and_right,exists_or]

theorem every_signal (x : A.Nodes) (h : ∀ y, Child x y → Signals (app p y.val) (P y)) :
    Signals (app (app every p) x.val) (∀ y, Child x y → P y) := by
  induction x using Insertion.induction with
  | e i =>
    rw [every_empty]
    exact Signals.yes.congr (by simp [child_empty])
  | a x y _ ih =>
    rw [every_add]
    apply ((h x ((child_add _ _ _).mpr (.inl rfl))).and
      (ih fun z e => h z ((child_add _ _ _).mpr (.inr e)))).congr
    simp [child_add,or_imp,forall_and]

end Hstar.Observation.Completion.Insertion
