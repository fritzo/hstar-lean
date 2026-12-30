module

public import Hstar.Oracle.FreshTotal
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder

/-! # Guarded zero-set induction as a rank-zero conditional order
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Generation
local notation "BOT" => embed (⊥ : Behavior)

variable {D : Completion → Prop} {e g : Completion}

theorem all_eq (hg : Guards D g) (f t : Completion) :
    app g f = app g t ↔ ∀ x, D x → app f x = app t x := by
  rw [le_antisymm_iff,hg,hg]
  exact ⟨fun h x d => le_antisymm (h.1 x d) (h.2 x d),
    fun h => ⟨fun x d => (h x d).le,fun x d => (h x d).ge⟩⟩

theorem all_zeros (he : Enumerates D e) (p : Completion) :
    app e p = BOT ↔ ∀ x, D x → app p x = BOT := by
  rw [he]
  constructor
  · exact fun h x d => le_antisymm ((le_iSup
      (fun y : {x // D x} => app p y.val) ⟨x,d⟩).trans h.le) (embed_bot_le _)
  exact fun h => le_antisymm (iSup_le fun y => (h _ y.property).le) (embed_bot_le _)

theorem all_imp (hg : Guards D g) (p q : Completion) :
    app g q ≤ app g (comp (embed Behavior.div) p) ↔
      ∀ x, D x → app p x = BOT → app q x = BOT := by
  rw [hg]
  simp only [comp_apply,Kernel.implies]

def kernelStep (g f : Completion) :=
  comp g (comp (app (embed (Algebra.denote Term.b)) (embed Behavior.div)) f)

theorem kernelStep_at (hg : Guards D g) (f p : Completion) :
    app g p ≤ app (kernelStep g f) p ↔
      ∀ x, D x → app (app f p) x = BOT → app p x = BOT := by
  rw [kernelStep,comp_apply,comp_apply]
  exact all_imp hg _ _

/-- The compact form uses the same predicate argument on both sides.
The operator need not respect the data projection. -/
theorem compact_total {d : Query} (hd : d.Accepts = D)
    (he : Enumerates D e) (hg : Guards D g) (f : Completion) :
    Small.Total Small.Implies d f ↔ Entails g (kernelStep g f) e BOT := by
  rw [Small.total_at,Entails]
  simp only [hd,kernelStep_at hg,bot_apply]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [← all_zeros he]
  exact ⟨Eq.le,fun h => le_antisymm h (embed_bot_le _)⟩

end Hstar.Observation.Completion.Reflection.Finite
