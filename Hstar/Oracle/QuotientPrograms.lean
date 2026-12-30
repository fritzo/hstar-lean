module

public import Hstar.Oracle.UniqueRows
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback

/-! # Quotient objects as enumerators of their fibers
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
local notation "C" => embed (Algebra.denote Term.c)
variable {α β : Type} (A : DataPrograms α) (q : α → β)

/-- A positive equality test on presentations. -/
structure Identifies (e : Completion) : Prop where
  same : ∀ i j, q i = q j → A.gate e i j = I
  diff : ∀ i j, q i ≠ q j → A.gate e i j = BOT

def fiber (b : β) := ⨆ i : {i // q i = b}, app box (A.point i.val)

theorem fiber_at (b : β) (p : Completion) :
    app (A.fiber q b) p = ⨆ i : {i // q i = b}, app p (A.point i.val) := by
  rw [fiber,iSup_app_left]
  simp only [box_at]

def collapse (e : Completion) := app C (A.rows e)

variable {A q} {e : Completion}

theorem Identifies.collapse_at (h : A.Identifies q e) (i : α) :
    app (A.collapse e) (A.point i) = A.fiber q (q i) := by
  apply ext_app
  intro p
  rw [collapse,tran_apply,rows_at,fiber_at]
  apply le_antisymm
  · apply iSup_le
    intro j
    change app (A.gate e i j) _ ≤ _
    by_cases k : q i = q j
    · rw [h.same _ _ k,identity_apply]
      exact le_iSup (fun t : {t // q t = q i} => app p (A.point t.val)) ⟨j,k.symm⟩
    rw [h.diff _ _ k,bot_apply]
    exact embed_bot_le _
  refine iSup_le fun j => le_iSup_of_le j.val ?_
  change _ ≤ app (A.gate e i j.val) _
  rw [h.same _ _ j.property.symm,identity_apply]

variable (A q)

def overlap := Orbit.shift (Orbit.shift A.test)

theorem overlap_at (a b : β) :
    app (app A.overlap (A.fiber q a)) (A.fiber q b) =
    ⨆ i : {i // q i = a}, ⨆ j : {j // q j = b},
      app (app A.test (A.point i.val)) (A.point j.val) := by
  rw [overlap,Orbit.shift_at,fiber_at]
  simp only [Orbit.shift_at,fiber_at]

theorem overlap_same (s : Function.Surjective q) (a : β) :
    app (app A.overlap (A.fiber q a)) (A.fiber q a) = I := by
  rw [overlap_at]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => ?_
    by_cases h : i.val = j.val
    · rw [h,A.same]
    rw [A.diff _ _ h]
    exact embed_bot_le _
  obtain ⟨i,rfl⟩ := s a
  exact le_iSup_of_le ⟨i,rfl⟩ (le_iSup_of_le ⟨i,rfl⟩ (A.same i).ge)

theorem overlap_diff (a b : β) (h : a ≠ b) :
    app (app A.overlap (A.fiber q a)) (A.fiber q b) = BOT := by
  rw [overlap_at]
  refine le_antisymm (iSup_le fun i => iSup_le fun j => ?_) (embed_bot_le _)
  exact (A.diff _ _ (fun eq => h (i.property.symm.trans
    ((congrArg q eq).trans j.property)))).le

variable {A q}

/-- The enumerator uses the presentation test. Equality uses only ordinary
equality on representatives and works by testing overlap. -/
def Identifies.quotient (h : A.Identifies q e) (s : Function.Surjective q) : DataPrograms β where
  point := A.fiber q
  enum := comp A.enum (Orbit.shift (A.collapse e))
  test := A.overlap
  enumerate p := by
    rw [comp_apply,A.enumerate]
    simp only [Orbit.shift_at,h.collapse_at]
    exact le_antisymm (iSup_le fun i => le_iSup_of_le (q i) le_rfl) (iSup_le fun b => by
      obtain ⟨i,rfl⟩ := s b
      exact le_iSup_of_le i le_rfl)
  same := A.overlap_same q s
  diff := A.overlap_diff q

theorem Identifies.equal (h : A.Identifies q e) (s : Function.Surjective q) (i j : α) :
    app (A.collapse e) (A.point i) = app (A.collapse e) (A.point j) ↔ q i = q j := by
  rw [h.collapse_at,h.collapse_at]
  exact (h.quotient s).injective.eq_iff

end Hstar.Observation.Completion.DataPrograms
