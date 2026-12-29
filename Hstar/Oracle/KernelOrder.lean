module

public import Hstar.Oracle.ChurchPower
public import Hstar.Oracle.ChurchReadback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
public import Hstar.Oracle.Induction
import Hstar.StrictPairCompleteness

/-! # Consequence as order and numerical sets as kernels -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "C" => embed (Algebra.denote Term.c)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)

namespace Kernel

theorem nonzero {x : Completion} (hx : x ≠ BOT) : app DIV x = TOP := by
  have h : ¬ ∀ b : Below x, b.val = ⊥ := by
    intro he
    exact hx (le_antisymm ((iSup_embed_below x).ge.trans
      (iSup_le fun b => by rw [he b])) (embed_bot_le _))
  obtain ⟨b,hb⟩ := not_forall.mp h
  exact le_antisymm (le_embed_top _) ((congrArg embed
    (Behavior.div_eq_top_of_ne_bot hb)).ge.trans (embed_app_le le_rfl b.property))

theorem implies (x y : Completion) :
    y ≤ app DIV x ↔ (x = BOT → y = BOT) := by
  by_cases h : x = BOT
  · rw [h, app_embed, Behavior.div_bot]
    exact ⟨fun hy _ => le_antisymm hy (embed_bot_le _),fun hy => (hy rfl).le⟩
  rw [nonzero h]
  exact ⟨fun _ e => (h e).elim,fun _ => le_embed_top _⟩

theorem consequence (p q : Completion) :
    q ≤ comp DIV p ↔ ∀ x, app p x = BOT → app q x = BOT := by
  constructor
  · intro h x
    rw [← implies, ← comp_apply]
    exact app_mono h le_rfl
  intro h
  apply le_of_app_le
  intro x
  rw [comp_apply, implies]
  exact h x

theorem discharge (p q r : Completion) :
    r ≤ comp DIV (p ⊔ q) ↔ ∀ x, app p x = BOT → app q x = BOT → app r x = BOT := by
  rw [consequence]
  have e (a b : Completion) : a ⊔ b = BOT ↔ a = BOT ∧ b = BOT := by
    exact ⟨fun h => ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
      le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩,
      fun ⟨ha,hb⟩ => by rw [ha, hb, sup_idem]⟩
  simp only [sup_app, e, and_imp]

end Kernel

namespace Church

def zeros (p : Completion) : Set ℕ := {n | app p (atom n) = BOT}

theorem restriction (p q : Completion) :
    guard q ≤ guard (comp DIV p) ↔ zeros p ⊆ zeros q := by
  rw [guard_le]
  simp only [comp_apply, Kernel.implies]
  exact ⟨fun h _ => h _, fun h _ hx => h hx⟩

theorem negative_order (p q : Completion) :
    guard (comp DIV q) ≤ guard (comp DIV p) ↔ name (zeros p) ≤ name (zeros q) := by
  rw [restriction, inclusion]
  have e : zeros (comp DIV q) = zeros q := by
    ext n
    change app (comp DIV q) (atom n) = BOT ↔ _
    rw [comp_apply]
    change _ ↔ app q (atom n) = BOT
    constructor
    · intro h
      by_contra he
      exact Behavior.bot_ne_top (embedding.injective (h.symm.trans (Kernel.nonzero he)))
    intro h
    rw [h, app_embed, Behavior.div_bot]
  rw [e]

/-- The pair of fields can be used independently as partial evidence. -/
theorem interval (h x : Completion) :
    support x ⊆ zeros h ↔ ∃ s : Set ℕ, support x ⊆ s ∧ s ⊆ zeros h :=
  ⟨fun e => ⟨_,Set.Subset.rfl,e⟩,fun ⟨_,a,b⟩ => a.trans b⟩

theorem consistent {h x : Completion} (e : app h x = BOT) : support x ⊆ zeros h :=
  fun _ hn => le_antisymm ((app_mono le_rfl hn).trans_eq e) (embed_bot_le _)

theorem maximal (x : Completion) : zeros (annihilator x) = support x :=
  Set.ext fun _ => annihilator_apply_eq_bot

/-- A finite left spine for each numeral probe. -/
def atArg (a : Completion) := app (app C I) a

theorem atArg_apply (a x : Completion) : app (atArg a) x = app x a := by
  rw [atArg, tran_apply, identity_apply]

def spine : ℕ → Completion
  | 0 => comp (atArg BOT) (atArg TOP)
  | n + 1 => comp (spine n) (comp (atArg I) (atArg BOT))

def observer (n : ℕ) := comp (spine n) (comp (atArg K) (atArg R))

theorem observer_apply (n : ℕ) (x : Completion) : app (observer n) x = probe n x := by
  have e (m : ℕ) (a : Completion) : app (spine m) a = path m a := by
    induction m generalizing a with
    | zero => simp only [spine, comp_apply, atArg_apply, path]
    | succ _ ih => simp only [spine, comp_apply, atArg_apply, path, ih]
  simp only [observer, comp_apply, atArg_apply, e, probe]

def reject (s : Set ℕ) := ⨆ n : ↥(sᶜ : Set ℕ), observer n.val

theorem reject_at (s : Set ℕ) (n : ℕ) :
    app (reject s) (atom n) = BOT ↔ n ∈ s := by
  rw [reject, iSup_app_left]
  constructor
  · intro h
    by_contra he
    have e := (le_iSup (fun m : ↥(sᶜ : Set ℕ) => app (observer m.val) (atom n)) ⟨n,he⟩).trans h.le
    change app (observer n) (atom n) ≤ BOT at e
    rw [observer_apply, probe_atom, ite_eq_left rfl] at e
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) e))
  intro hn
  refine le_antisymm (iSup_le fun m => ?_) (embed_bot_le _)
  rw [observer_apply, probe_atom, ite_eq_right (show m.val ≠ n from fun e => m.property (e ▸ hn))]

theorem reject_name (s t : Set ℕ) : app (reject s) (name t) = BOT ↔ t ⊆ s := by
  constructor
  · intro h n hn
    exact (reject_at s n).mp (consistent h ((member n t).mpr hn))
  intro h
  rw [reject, iSup_app_left]
  refine le_antisymm (iSup_le fun m => ?_) (embed_bot_le _)
  rw [observer_apply, probe, name, iSup_app_left, iSup_app_left, path_sup]
  refine iSup_le fun n => ?_
  change probe m.val (atom n.val) ≤ BOT
  rw [probe_atom, ite_eq_right (show m.val ≠ n.val from fun e => m.property (e ▸ h n.property))]

theorem dual (s : Set ℕ) : zeros (reject s) = s := Set.ext (reject_at s)

theorem reject_order (s t : Set ℕ) : reject t ≤ reject s ↔ s ⊆ t := by
  constructor
  · intro h
    rw [← reject_name]
    exact le_antisymm ((app_mono h le_rfl).trans_eq ((reject_name s s).mpr Set.Subset.rfl))
      (embed_bot_le _)
  intro h
  exact iSup_le fun n => le_iSup (fun m : ↥(sᶜ : Set ℕ) => observer m.val) ⟨n.val,fun he => n.property (h he)⟩

theorem zero_envelope (p y : Completion) :
    y ≤ name (zeros p) ↔
      ∀ h, Additive h → guard h ≤ guard (comp DIV p) → app h y = BOT := by
  constructor
  · intro hy h ha hg
    have hz := (restriction p h).mp hg
    refine le_antisymm ((app_mono le_rfl hy).trans ?_) (embed_bot_le _)
    rw [name, ha.app_iSup]
    exact iSup_le fun n => (show app h (atom n.val) = BOT from hz n.property).le
  intro he
  apply annihilator_apply_eq_bot.mp
  apply he _ (annihilator_additive _)
  rw [restriction, maximal, support_name]

end Church
end Hstar.Observation.Completion
