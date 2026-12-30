module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower
import Hstar.ConjunctionBounds
public import Hstar.Oracle.UniqueRecursion

/-! # A graph test without input or output projections
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation
local notation "DIV" => embed Behavior.div

variable {α : Type} (A : DataPrograms α) (e : Completion)

/-- Replace the equality test in restriction by an arbitrary edge program. -/
def rows := comp (Orbit.shift e) (guard A.enum)

def gate (i j : α) := app (app e (A.point i)) (A.point j)

def link (i j : α) := A.gate e i j ≠ BOT

def Clean := app A.enum (app (A.rows e) BOT) = BOT

theorem rows_at (p i : Completion) :
    app (app (A.rows e) p) i =
      ⨆ j, app (app (app e i) (A.point j)) (app p (A.point j)) := by
  rw [rows,comp_apply,Orbit.shift_at,guard_apply,A.enumerate]
  simp only [subs_apply]

theorem rows_mono {x y : Completion} (h : ∀ j, app x (A.point j) ≤ app y (A.point j)) :
    app (A.rows e) x ≤ app (A.rows e) y := by
  apply le_of_app_le
  intro i
  rw [rows_at,rows_at]
  exact iSup_mono fun j => app_mono le_rfl (h j)

theorem clean_iff : A.Clean e ↔ ∀ i j, app (A.gate e i j) BOT = BOT := by
  simp only [Clean,le_antisymm_iff,embed_bot_le,and_true,A.enumerate,rows_at,iSup_le_iff,
    gate,bot_apply]

theorem rows_depends : A.Depends (A.link e) (A.rows e) := by
  intro x y i h
  rw [rows_at,rows_at]
  apply iSup_mono
  intro j
  by_cases k : A.link e i j
  · exact app_mono le_rfl (h _ k)
  change app (A.gate e i j) _ ≤ app (A.gate e i j) _
  rw [not_ne_iff.mp k,bot_apply,bot_apply]

theorem rows_seeded (w : WellFounded (fun j i => A.link e i j)) : Seeded (A.rows e) := by
  intro x y hx hy
  have k := (A.rows_depends e).compare w (app_mono (le_refl A.restrict) hx)
    (app_mono le_rfl hy)
  exact hx.trans (sup_le le_rfl ((A.rows_mono e ((A.restrict_order _ _).mp k)).trans hy))

theorem open_gate {f : Completion} (h : app f BOT = BOT) (n : f ≠ BOT) : app f TOP = TOP := by
  have k : ¬ ∀ b : Below f, b.val = ⊥ := by
    intro he
    exact n (le_antisymm ((iSup_embed_below f).ge.trans
      (iSup_le fun b => by rw [he b])) (embed_bot_le _))
  obtain ⟨b,hb⟩ := not_forall.mp k
  have h0 := (embed_le_iff _ _).mp ((embed_app_le b.property (le_refl BOT)).trans h.le)
  have ht := embed_app_le b.property (le_refl TOP)
  rw [Behavior.app_top_eq_top_of_strict_of_ne_bot b.val (le_bot_iff.mp h0) hb] at ht
  exact le_antisymm (le_embed_top _) ht

theorem rows_iff (s : A.Clean e) :
    UniqueFix (A.rows e) ↔ WellFounded (fun j i => A.link e i j) := by
  refine ⟨fun u => ?_,fun w => (A.rows_seeded e w).unique⟩
  let R := fun j i => A.link e i j
  obtain ⟨p,hp⟩ := A.realize {i | Acc R i}
  let q := comp DIV p
  have good (i : α) : app q (A.point i) = BOT ↔ Acc R i := by
    rw [show q = comp DIV p from rfl,comp_apply,Kernel.normalize_zero]
    exact Set.ext_iff.mp hp i
  have bad (i : α) (k : ¬ Acc R i) : app q (A.point i) = TOP :=
    (comp_apply _ _ _).trans (Kernel.nonzero (fun t => k (Set.ext_iff.mp hp i |>.mp t)))
  have up (i : α) : app q (A.point i) ≤ app (app (A.rows e) q) (A.point i) := by
    by_cases hi : Acc R i
    · rw [(good _).mpr hi]
      exact embed_bot_le _
    obtain ⟨j,hj,h⟩ : ∃ j, R j i ∧ ¬ Acc R j := by
      by_contra! no
      exact hi (Acc.intro _ no)
    rw [rows_at]
    apply le_iSup_of_le j
    change _ ≤ app (A.gate e i j) (app q (A.point j))
    rw [bad _ h,open_gate ((A.clean_iff e).mp s i j) hj]
    exact le_embed_top _
  have z (i : α) : app (app (A.rows e) BOT) (A.point i) = BOT := by
    rw [rows_at]
    exact le_antisymm (iSup_le fun j => by rw [bot_apply]; exact ((A.clean_iff e).mp s i j).le)
      (embed_bot_le _)
  have down : app (A.rows e) (app (A.rows e) BOT) ≤ app (A.rows e) BOT :=
    A.rows_mono e fun j => by rw [z,bot_apply]
  have le := u (A.rows_mono e up) down
  exact ⟨fun i => (good i).mp (le_antisymm
    ((up i).trans ((app_mono le le_rfl).trans_eq (z i))) (embed_bot_le _))⟩

end Hstar.Observation.Completion.DataPrograms
