module

public import Hstar.Oracle.TableBits
import Hstar.UniversalAdditivity
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Conjunction cannot act on both endpoints of a nonconstant projection
-/

@[expose] public section
namespace Hstar.Observation.Completion.TableLaws
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

theorem corners (f : Completion) :
    app (app f TOP) TOP = app (app f BOT) TOP ⊔ app (app f TOP) BOT := by
  approximate_completion
  rename_i i
  generalize (i f).val = b
  induction b using Quotient.inductionOn with
  | h b =>
    have h := (HeadExpr.app (.app (.const b) (.var (0 : Fin 2))) (.var 1)).eval_top_eq_sup_killed
    simp only [HeadExpr.eval,HeadExpr.killedEnv,ite_true,ite_false,
      show (1 : Fin 2) ≠ 0 from by decide,show (0 : Fin 2) ≠ 1 from by decide] at h
    exact h

theorem endpoints (f p q : Completion) :
    app (app f (app p TOP)) (app q TOP) =
      app (app f (app p BOT)) (app q TOP) ⊔ app (app f (app p TOP)) (app q BOT) := by
  simpa only [comp_apply,Orbit.shift_at] using corners (comp (Orbit.shift q) (comp f p))

theorem no_meet (f p : Completion) (a : app (app f (app p BOT)) (app p TOP) ≤ app p BOT)
    (b : app (app f (app p TOP)) (app p BOT) ≤ app p BOT)
    (c : app p TOP ≤ app (app f (app p TOP)) (app p TOP)) :
    ∀ x, app p x = app p BOT := by
  rw [endpoints] at c
  exact fun x => le_antisymm ((app_mono le_rfl (le_embed_top x)).trans
    (c.trans (sup_le a b))) (app_mono le_rfl (embed_bot_le _))

theorem bit_gap (p : Completion) (lo : app p BOT = BOT) (hi : app p TOP = I) : False := by
  have k := no_meet I p
  simp only [lo,hi,identity_apply,bot_apply,le_refl,forall_const] at k
  exact Plotkin.idB_ne_bot (embedding.injective (hi.symm.trans (k TOP)))

/-- No retraction onto just the codes for the eight inputs. -/
theorem no_projection (p : Completion) (bound : ∀ x, ∃ a, app p x = input a)
    (fixes : ∀ a, app p (input a) = input a) : False := by
  obtain ⟨a,u⟩ := bound BOT
  obtain ⟨b,v⟩ := bound TOP
  have e : a = ⊥ := by
    apply le_bot_iff.mp
    rw [← input_order,← u,← fixes ⊥]
    exact app_mono le_rfl (embed_bot_le _)
  have d : b = Top.top := by
    apply top_le_iff.mp
    rw [← input_order,← v,← fixes Top.top]
    exact app_mono le_rfl (le_embed_top _)
  apply bit_gap (comp Shallow.Basis.concrete.hd p)
  · rw [comp_apply,u,e,input,Shallow.Basis.hd_pair]
    rfl
  rw [comp_apply,v,d,input,Shallow.Basis.hd_pair]
  rfl

end Hstar.Observation.Completion.TableLaws
