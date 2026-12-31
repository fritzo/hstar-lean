module

public import Hstar.Oracle.ObserverType
public import Hstar.TypeIntersection
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverOrbit

/-! # Ordinary type intersection for observers -/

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
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)

theorem composite (c p d q : Completion) :
    restrict c p ◆ restrict d q = restrict (d ◆ c) (p ⊔ q ◆ c) := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  simp only [at_point,comp_apply,sup_app,sup_assoc]

theorem alternating (a : V ⋅ r = r) (b : V ⋅ t = t) : P ⋅ r ⋅ t = V ⋅ (r ◆ t) := by
  rw [intersection_apply]
  apply le_antisymm
  · apply app_mono le_rfl
    apply sup_le <;> apply le_of_app_le <;> intro x <;> rw [comp_apply]
    · exact app_mono le_rfl (extensive b x)
    exact extensive a _
  apply le_of_app_le
  intro f
  apply closure_le (le_closure _ _)
  have k := map_closure_le (r ⊔ t) f
  rw [sup_app,sup_le_iff] at k
  rw [comp_apply]
  exact (app_mono le_rfl k.2).trans k.1

private theorem Code.increasing (a : Code r) (b : Code t) : I ≤ t ⋅ I ◆ r ⋅ I := by
  apply le_of_app_le
  intro x
  rw [comp_apply]
  apply le_trans (app_mono (extensive a.closed I) le_rfl)
  exact (identity_apply _).ge.trans (app_mono (extensive b.closed I) le_rfl)

theorem Code.inter (a : Code r) (b : Code t) : Code (P ⋅ r ⋅ t) := by
  have i := a.increasing b
  rw [alternating a.closed b.closed,← a.shape,← b.shape,composite,iteration i]
  apply guarded (closure_closed _)
  apply binary_of
  intro x
  rw [sup_app,comp_apply]
  rcases dichotomy a.binary x with k|k
  · rw [k,sup_eq_right.mpr (embed_bot_le _)]
    exact dichotomy b.binary _
  rw [k,sup_eq_left.mpr (le_embed_top _)]
  exact .inr rfl

theorem Code.has_inter (a : Code r) (b : Code t) :
    Has (P ⋅ r ⋅ t) x ↔ Has r x ∧ Has t x := by
  constructor
  · intro h
    have e : r ⊔ t ≤ P ⋅ r ⋅ t := by
      rw [intersection_apply]
      apply le_of_app_le
      intro y
      exact (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)
    exact ⟨(a.subtype (a.inter b)).mp (le_sup_left.trans e) _ h,
      (b.subtype (a.inter b)).mp (le_sup_right.trans e) _ h⟩
  rintro ⟨l,m⟩
  have i := a.increasing b
  rw [alternating a.closed b.closed,← a.shape,← b.shape,composite,iteration i,has_guard]
  constructor
  · apply closure_fixed
    rw [comp_apply,l.2,m.2]
  rw [sup_app,comp_apply,l.1,l.2,m.1,sup_idem]

end Domain
end Dependent
end Hstar.Observation.Completion
