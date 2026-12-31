module

public import Hstar.Oracle.StageFormula
import Hstar.Oracle.StageTheory
import Hstar.Oracle.FirstOrderExport
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkSupport
import Hstar.Oracle.ComplementMask

/-! # A native equation via set-theoretic induction

The elementary background specifies unfolding, a zero test with one
nonzero answer, and application of identity and postcomposition.
The fact about membership stages supplies the induction principle.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Clock
open Work (Bundle Certified Proves)
open DataTerms (value value_app value_bot)
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "D" => Term.div
local notation "BOT" => Term.bottom
local notation "v" i => Exp.var i
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}

def detect := Term.b.app D

structure Elementary (o : Ops A) : Prop where
  identity : ∀ x, o.ap (o.const I) x = x
  unfold : ∀ f, o.post Y f = o.ap f (o.post Y f)
  compose : ∀ f x, o.ap (o.post detect f) x = o.post D (o.ap f x)
  zero : o.post D (o.const BOT) = o.const BOT
  test : ∀ x y, (x = o.const BOT ↔ y = o.const BOT) → o.post D x = o.post D y
  reflect : ∀ x, o.post D x = o.const BOT → x = o.const BOT

theorem Elementary.strict (a : Elementary o) (i : Induction o) (f : A) :
    o.post Y f = o.const BOT ↔ o.ap f (o.const BOT) = o.const BOT := by
  constructor
  · intro h
    have k := a.unfold f
    rw [h] at k
    exact k.symm
  intro h
  have e (x : A) : unchanged o (o.const I) x ↔ x = o.const BOT := by
    rw [unchanged,a.identity,a.identity]
  apply (e _).mp
  apply i
  intro x hx
  rw [e,(e x).mp hx,h]

/-- Only the zero behavior of the fixed points has to be compared. -/
theorem Elementary.fusion (a : Elementary o) (i : Induction o) (f : A) :
    o.post Y (o.post detect f) = o.post D (o.post Y f) := by
  have t (x) : o.post D x = o.const BOT ↔ x = o.const BOT :=
    ⟨a.reflect x,fun k => k.symm ▸ a.zero⟩
  have u := a.unfold (o.post detect f)
  rw [a.compose] at u
  refine u.trans (a.test _ _ ?_)
  rw [← t,← u,a.strict i,a.strict i,a.compose,t]

def base : Form 0 :=
  .meet (.all (.eq (.ap (.lit I) (v 0)) (v 0)))
  (.meet (.all (.eq (.post Y (v 0)) (.ap (v 0) (.post Y (v 0)))))
  (.meet (.all (.all (.eq (.ap (.post detect (v 1)) (v 0)) (.post D (.ap (v 1) (v 0))))))
  (.meet (.eq (.post D (.lit BOT)) (.lit BOT))
  (.meet (.all (.all (.imp (.iff (.eq (v 1) (.lit BOT)) (.eq (v 0) (.lit BOT)))
    (.eq (.post D (v 1)) (.post D (v 0))))))
    (.all (.imp (.eq (.post D (v 0)) (.lit BOT)) (.eq (v 0) (.lit BOT))))))))

theorem base_iff : base.true o ↔ Elementary o := by
  simp only [base,Form.true,Form.holds,Form.holds_imp,Form.holds_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.identity,h.unfold,h.compose,h.zero,h.test,h.reflect⟩⟩

theorem elementary : Elementary concrete := by
  refine ⟨identity_apply,UniqueFix.unfold,?_,?_,?_,?_⟩
  · intro f x
    change app (app (value detect) f) x = app (value D) (app f x)
    rw [detect,value_app]
    exact comp_apply _ _ _
  · change app (value D) (value BOT) = value BOT
    rw [value_bot]
    exact Reflection.Complement.div_zero
  · intro x y h
    change (x = value BOT ↔ y = value BOT) at h
    rw [value_bot] at h
    exact Work.Support.eq h
  intro x
  change app (value D) x = value BOT → x = value BOT
  rw [value_bot]
  exact (Work.Support.test _).mp

def bridge (b : Bool) := theory b premise ++ [fact base]

theorem certified_bridge (b : Bool) : Certified (bridge b) :=
  (sound b).append (Work.certified_cons (fun _ _ => claim_iff.mpr (base_iff.mpr elementary)) Work.nil)

theorem derive_detect (h : Work.core b ⊆ s) (i : fact premise ∈ s) (j : fact base ∈ s) :
    Proves s (.eq (Y ◆ detect) (D ◆ Y)) := by
  have e : Proves s (claim base) := .fire j (fun _ => .k) (fun _ u => nomatch u)
  apply exportCompose h
  apply derive h (FirstOrder.combine h e (derive_induction h i))
  intro A _ o k
  exact (base_iff.mp k.1).fusion ((inductionLaw_iff o).mp k.2)

theorem y_comp_detect (b : Bool) : Proves (bridge b) (.eq (Y ◆ detect) (D ◆ Y)) :=
  derive_detect (b := b) (fun _ j => List.mem_append_left _ (core_in b premise j))
    (List.mem_append_left _ (fact_in b premise)) (List.mem_append_right _ (.head _))

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Clock
