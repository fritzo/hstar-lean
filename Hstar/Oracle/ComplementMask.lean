module

import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompactGuard

/-! # A single equation for a strict complement on selectable data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Complement
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

variable {D : Completion → Prop} {e : Completion}

theorem apart : BOT ≠ TOP := fun h => Behavior.bot_ne_top (embedding.injective h)

theorem div_zero : app DIV BOT = BOT := by rw [app_embed, Behavior.div_bot]

theorem div_top (x : Completion) : app DIV x = TOP ↔ x ≠ BOT :=
  ⟨fun h b => apart (div_zero.symm.trans (b ▸ h)), Kernel.nonzero⟩

theorem join_zero (x y : Completion) : x ⊔ y = BOT ↔ x = BOT ∧ y = BOT :=
  ⟨fun h => ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
    le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩,
    fun ⟨h,k⟩ => by rw [h,k,sup_idem]⟩

/-- Nonzero answers must also be strict. -/
def Mask (w f : Completion) :=
  (w = BOT ↔ f ≠ BOT) ∧ app w BOT = BOT

theorem mask_iff (w f : Completion) :
    app w (app DIV f) = BOT ∧ app DIV (w ⊔ f) = TOP ↔ Mask w f := by
  rw [div_top,Ne,join_zero]
  constructor
  · rintro ⟨h,l⟩
    refine ⟨⟨fun b c => l ⟨b,c⟩,fun c => (Merge.switch h).resolve_right c⟩,
      le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans_eq h) (embed_bot_le _)⟩
  rintro ⟨m,s⟩
  refine ⟨?_,fun ⟨a,b⟩ => m.mp a b⟩
  by_cases c : f = BOT
  · rw [c,div_zero,s]
  rw [m.mpr c,bot_apply]

theorem strict_needed : (TOP = BOT ↔ BOT ≠ BOT) ∧ ¬ Mask TOP BOT := by
  refine ⟨iff_of_false apart.symm (fun b => b rfl),fun h => apart.symm ?_⟩
  exact (top_apply BOT).symm.trans h.2

theorem guard_bot (he : Enumerates D e) (p : Completion) :
    app (app (guard e) p) BOT = BOT := by
  rw [guard_apply,Finite.all_zeros he]
  intro x _
  rw [subs_apply,bot_apply,bot_apply]

/-- Hiding any zero test in a guarded equality costs just a join with DIV. -/
theorem fuse (he : Enumerates D e) (p q t : Completion) :
    app DIV t ⊔ app (guard e) p = app (guard e) q ↔
      t = BOT ∧ app (guard e) p = app (guard e) q := by
  by_cases z : t = BOT
  · rw [z,div_zero,sup_eq_right.mpr (embed_bot_le _)]
    simp
  rw [Kernel.nonzero z,sup_eq_left.mpr (le_embed_top _)]
  refine iff_of_false (fun h => apart.symm ?_) (fun h => z h.1)
  exact (top_apply BOT).symm.trans (by rw [h,guard_bot he])

def bad (e w f : Completion) := app e (app (app S w) (comp DIV f))

def check (e w f : Completion) :=
  app DIV (bad e w f) ⊔ app (guard e) (comp DIV (w ⊔ f))

theorem check_iff (he : Enumerates D e) (hs : Selectable D) (w f : Completion) :
    check e w f = app (guard e) TOP ↔ ∀ x, D x → Mask (app w x) (app f x) := by
  rw [check,fuse he,bad,Finite.all_zeros he,Finite.all_eq (guard_exact he hs)]
  simp only [subs_apply,comp_apply,top_apply,sup_app,← mask_iff]
  exact ⟨fun ⟨a,b⟩ x d => ⟨a x d,b x d⟩,
    fun h => ⟨fun x d => (h x d).1,fun x d => (h x d).2⟩⟩

/-- Selectors supply arbitrary tables of identity and bottom in the completion. -/
theorem table (hs : Selectable D) (P : Completion → Prop) :
    ∃ w, ∀ x, D x → (P x → app w x = I) ∧ (¬ P x → app w x = BOT) := by
  choose p hp hq using fun x : {x // D x ∧ P x} => hs x.val x.property.1
  refine ⟨⨆ x, p x, fun y hy => ?_⟩
  rw [iSup_app_left]
  constructor
  · intro a
    refine le_antisymm (iSup_le fun x => ?_) (le_iSup_of_le ⟨y,hy,a⟩ (hp _).ge)
    by_cases b : y = x.val
    · rw [b,hp]
    rw [hq x y hy b]
    exact embed_bot_le _
  intro a
  exact le_antisymm (iSup_le fun x =>
    (hq x y hy (fun b => a (b.symm ▸ x.property.2))).le) (embed_bot_le _)

theorem exists_check (he : Enumerates D e) (hs : Selectable D) (f : Completion) :
    ∃ w, check e w f = app (guard e) TOP := by
  obtain ⟨w,h⟩ := table hs (fun x => app f x = BOT)
  refine ⟨w,(check_iff he hs w f).mpr fun x d => ?_⟩
  by_cases c : app f x = BOT
  · rw [(h x d).1 c,Mask,identity_apply,c]
    exact ⟨iff_of_false (fun b => Plotkin.idB_ne_bot (embedding.injective b))
      (fun b => b rfl),rfl⟩
  rw [(h x d).2 c,Mask,bot_apply]
  exact ⟨iff_of_true rfl c,rfl⟩

end Hstar.Observation.Completion.Reflection.Complement
