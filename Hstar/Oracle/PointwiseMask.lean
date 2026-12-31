module

public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.TestBand
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TestTerms

/-! # Exact scope of pointwise erasure

A restriction that reads admitted entries verbatim and erases rejected
entries to arbitrary constants can always be replaced by a three-valued
test. An order comparison with a restriction need not test membership.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Reflection.Complement
local notation "DIV" => embed Behavior.div
local notation "C" => embed (Algebra.denote Term.c)

/-- On a rejected row, all entries have the same value. It need not be an extreme. -/
structure Erases (D : Completion → Prop) (r : Completion) : Prop where
  reads : ∀ x, D x → ∀ y, r ⋅ x ⋅ y = y
  drops : ∀ x, ¬ D x → ∀ y, r ⋅ x ⋅ y = r ⋅ x ⋅ BOT

variable {D : Completion → Prop} {p r x : Completion}

theorem Test.erases (a : Test p) : Erases (Pass p) p := by
  refine ⟨fun _ h y => by rw [show _ = I from h,identity_apply],?_⟩
  intro x n y
  rcases test_iff.mp a x with k|k|k
  · rw [k,bot_apply,bot_apply]
  · exact (n k).elim
  rw [k,top_apply,top_apply]

def normalize (r : Completion) := C ⋅ r ⋅ I ⊔ (DIV ◆ (C ⋅ r ⋅ BOT))

theorem normalize_at (r x : Completion) :
    normalize r ⋅ x = r ⋅ x ⋅ I ⊔ DIV ⋅ (r ⋅ x ⋅ BOT) := by
  rw [normalize,sup_app,comp_apply,tran_apply,tran_apply]

theorem Erases.success (h : Erases D r) (d : D x) : Pass (normalize r) x := by
  rw [Pass,normalize_at,h.reads x d,h.reads x d,Reflection.Complement.div_zero,sup_eq_left.mpr (embed_bot_le _)]

theorem Erases.failure (h : Erases D r) (d : ¬D x) :
    normalize r ⋅ x = BOT ∨ normalize r ⋅ x = TOP := by
  rw [normalize_at,h.drops x d]
  by_cases b : r ⋅ x ⋅ BOT = BOT
  · exact .inl (by rw [b,Reflection.Complement.div_zero,sup_idem])
  exact .inr (by rw [(div_top _).mpr b,sup_eq_right.mpr (le_embed_top _)])

theorem Erases.test (h : Erases D r) : Test (normalize r) := by
  apply test_iff.mpr
  intro x
  by_cases d : D x
  · exact .inr (.inl (h.success d))
  exact (h.failure d).imp_right Or.inr

theorem Erases.normal (h : Erases D r) : Pass (normalize r) x ↔ D x := by
  refine ⟨fun a => ?_,h.success⟩
  by_contra d
  rcases h.failure d with k|k
  · exact bot_ne_id (k.symm.trans a)
  exact top_ne_id (k.symm.trans a)

theorem erases_iff : (∃ r, Erases D r) ↔ ∃ p, Test p ∧ ∀ x, Pass p x ↔ D x := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,h.test,fun _ => h.normal⟩
  rintro ⟨p,a,k⟩
  rw [← show Pass p = D from funext fun x => propext (k x)]
  exact ⟨_,a.erases⟩

theorem Test.normalized (a : Test p) : normalize p = p := by
  apply ext_app
  intro x
  rw [normalize_at]
  rcases test_iff.mp a x with k|k|k
  · rw [k,bot_apply,bot_apply,Reflection.Complement.div_zero,sup_idem]
  · rw [k,identity_apply,identity_apply,Reflection.Complement.div_zero,sup_eq_left.mpr (embed_bot_le _)]
  rw [k,top_apply,sup_eq_left.mpr (le_embed_top _)]

/-- An infinite arrow domain can require leaving pointwise erasure altogether. -/
theorem no_eraser : ∃ d : Term, Test (DataTerms.value d) ∧
    ¬ ∃ r, Erases (fun f => ∀ x, Pass (DataTerms.value d) x → Pass SEMI (f ⋅ x)) r := by
  obtain ⟨d,a,k⟩ := Code.finite_obstruction
  exact ⟨d,a,mt erases_iff.mp k⟩

end Dependent
end Hstar.Observation.Completion
