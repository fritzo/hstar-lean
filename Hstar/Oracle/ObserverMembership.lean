module

public import Hstar.Oracle.ObserverType
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverGuard

/-! # Membership, emptiness and observer reindexing -/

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

theorem Code.member (a : Code r) : Has r x ↔ C ⋅ I ⋅ x ◆ r ≤ C ⋅ I ⋅ x := by
  constructor
  · intro h
    apply le_of_app_le
    intro f
    rw [comp_apply,tran_apply,identity_apply,tran_apply,identity_apply,h.eval a]
  intro h
  have i (f : Completion) : r ⋅ f ⋅ x = f ⋅ x := by
    have e := app_mono h (le_refl f)
    rw [comp_apply,tran_apply,identity_apply,tran_apply,identity_apply] at e
    exact le_antisymm e (app_mono (extensive a.closed _) le_rfl)
  exact ⟨(i _).trans (bot_apply _),(i _).trans (identity_apply _)⟩

theorem Code.canonical (a : Code r) : V ⋅ (r ⋅ I) = r ⋅ I ∧ r ⋅ BOT ◆ r ⋅ I = r ⋅ BOT := by
  have k (f x : Completion) : r ⋅ f ⋅ (r ⋅ I ⋅ x) = r ⋅ f ⋅ x := by
    have v := a.eval (r ⋅ f) x
    rw [idempotent a.closed] at v
    have i : x ≤ r ⋅ I ⋅ x := (identity_apply _).ge.trans (app_mono (extensive a.closed _) le_rfl)
    exact le_antisymm (le_sup_right.trans_eq v.symm) (app_mono le_rfl i)
  refine ⟨closure_of_comp (extensive a.closed I) ?_ |>.symm,?_⟩ <;>
    apply ext_app <;> intro x <;> rw [comp_apply,k]

theorem empty : Code TOP := by
  refine ⟨?_,?_,?_⟩
  · apply closure_of_extensive
    · intro x; rw [top_apply]; exact le_embed_top _
    intro x; simp only [top_apply,le_refl]
  · rw [top_apply]
    apply binary_of
    intro x
    exact Or.inr (top_apply _)
  apply ext_app
  intro f
  rw [at_arg,top_apply,top_apply,top_apply,sup_eq_left.mpr (le_embed_top _)]

theorem Code.empty_iff (a : Code r) : r = TOP ↔ ¬ ∃ x, Has r x := by
  constructor
  · rintro rfl ⟨x,k⟩
    have e := k.1
    rw [top_apply,top_apply] at e
    exact Behavior.bot_ne_top (embedding.injective e.symm)
  intro h
  exact le_antisymm (le_embed_top _) ((empty.subtype a).mpr (fun x k => (h ⟨x,k⟩).elim))

theorem Code.least (a : Code r) (e : r ≠ TOP) :
    IsLeast {x | Has r x} (r ⋅ I ⋅ BOT) := by
  obtain ⟨x,k⟩ := not_not.mp (mt a.empty_iff.mpr e)
  have j := le_antisymm ((app_mono (le_refl (r ⋅ BOT)) (embed_bot_le x)).trans_eq k.1)
    (embed_bot_le _)
  exact ⟨a.project j,fun y l => (app_mono le_rfl (embed_bot_le _)).trans_eq (show Has r y from l).2⟩

def Maps (r t f : Completion) := ∀ x, Has r x → Has t (f ⋅ x)

theorem Code.maps (a : Code r) (b : Code t) :
    Maps r t f ↔ r ◆ (C ⋅ B ⋅ f) ◆ t ≤ r ◆ (C ⋅ B ⋅ f) := by
  constructor
  · intro k
    apply le_of_app_le
    intro g
    rw [comp_apply,comp_apply,comp_apply,tran_apply,tran_apply,a.order]
    intro x i
    change (t ⋅ g ◆ f) ⋅ x ≤ (g ◆ f) ⋅ x
    rw [comp_apply,comp_apply,(k x i).eval b]
  intro h x i
  apply b.member.mpr
  apply le_of_app_le
  intro g
  rw [comp_apply,tran_apply,tran_apply,identity_apply,identity_apply]
  have k := app_mono h (le_refl g)
  rw [comp_apply,comp_apply,comp_apply,tran_apply,tran_apply,a.order] at k
  have u : (t ⋅ g ◆ f) ⋅ x ≤ (g ◆ f) ⋅ x := k x i
  rwa [comp_apply,comp_apply] at u

end Domain
end Dependent
end Hstar.Observation.Completion
