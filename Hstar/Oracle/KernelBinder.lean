module

public import Hstar.Oracle.BoundPairs
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ChurchInduction
import Hstar.Oracle.KernelOrder

/-! # Quantifying over completed bounds while retaining the shared argument -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "DIV" => embed Behavior.div
local notation "SEMI" => embed Behavior.rawSemi

theorem semi_bound (x : Completion) : app SEMI x ≤ I ↔ x ≤ I := by
  rw [app_right, iSup_le_iff]
  simp only [embed_le_iff, Hstar.Oracle.BohmSeparation.rawSemi_le_id_iff]
  constructor
  · intro h
    exact (iSup_embed_below x).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr (h b))
  exact fun h b => (embed_le_iff _ _).mp (b.property.trans h)

theorem semi_overflow {x : Completion} (hx : ¬ x ≤ I) : app SEMI x = TOP := by
  have h : ¬ ∀ b : Below x, embed b.val ≤ I :=
    fun e => hx ((iSup_embed_below x).ge.trans (iSup_le e))
  obtain ⟨b,hb⟩ := not_forall.mp h
  have he : ¬ app SEMI (embed b.val) ≤ I := mt (semi_bound _).mp hb
  rw [app_embed] at he
  rcases TestingLogic.isSemi_rawSemi b.val with e | e | e
  · exact (he (e.symm ▸ embed_bot_le _)).elim
  · rw [e] at he
    exact (he le_rfl).elim
  refine le_antisymm (le_embed_top _) (le_trans ?_ (app_mono (le_refl SEMI) b.property))
  rw [app_embed, e]

/-- A short annihilator with no explicit binder. -/
theorem identity_test : comp Y SEMI = annihilator I := by
  apply ext_app
  intro x
  rw [comp_apply]
  by_cases hx : x ≤ I
  · rw [annihilator_apply_of_le hx]
    exact le_antisymm (Y_le ((app_mono ((semi_bound x).mpr hx) le_rfl).trans_eq
      (identity_apply _))) (embed_bot_le _)
  rw [annihilator_apply_of_not_le hx, semi_overflow hx, ← Church.V_bot]
  exact le_antisymm (le_embed_top _) ((top_apply _).ge.trans (map_closure_le _ _))

local notation "CB" => app (embed (Algebra.denote Term.c)) B

/-- The right hand side sends h,x to DIV (h (v x)). -/
def mask (v : Completion) := comp (app B DIV) (app CB v)

theorem mask_at (v h x : Completion) :
    app (app (mask v) h) x = app DIV (app h (app v x)) := by
  rw [mask, comp_apply, tran_apply]
  change app (comp DIV (comp h v)) x = _
  rw [comp_apply, comp_apply]

theorem mask_iff (v q : Completion) :
    q ≤ mask v ↔ ∀ h x, app h (app v x) = BOT → app (app q h) x = BOT := by
  constructor
  · intro e h x
    rw [← implies, ← mask_at]
    exact app_mono (app_mono e le_rfl) le_rfl
  intro e
  apply le_of_app_le
  intro h
  apply le_of_app_le
  intro x
  rw [mask_at, implies]
  exact e h x

theorem closed_order (f q : Completion) :
    q ≤ mask (app V f) ↔
      ∀ x, app f x ≤ x → app (app q (annihilator x)) x = BOT := by
  rw [mask_iff]
  constructor
  · intro e x hx
    apply e
    rw [closure_fixed hx, annihilator_apply_of_le le_rfl]
  intro e h x he
  exact le_antisymm ((app_mono (app_mono le_rfl (le_annihilator_iff.mpr he))
    (le_closure _ _)).trans_eq (e _ (map_closure_le _ _))) (embed_bot_le _)

theorem bound_order (q : Completion) :
    q ≤ mask I ↔ app (embed (Algebra.denote boundPairs)) q = BOT := by
  rw [mask_iff]
  simp only [identity_apply]
  exact ⟨fun h => le_antisymm ((boundPairs_le_iff _ _).mpr fun a b e => (h a b e).le)
    (embed_bot_le _),fun h a b e => le_antisymm ((boundPairs_le_iff _ _).mp h.le a b e)
      (embed_bot_le _)⟩


theorem maximal_iff (v q : Completion) :
    q ≤ mask v ↔ ∀ x, app (app q (annihilator (app v x))) x = BOT := by
  rw [mask_iff]
  constructor
  · exact fun e x => e _ x (annihilator_apply_of_le le_rfl)
  intro e h x he
  exact le_antisymm ((app_mono (app_mono le_rfl (le_annihilator_iff.mpr he)) le_rfl).trans_eq
    (e x)) (embed_bot_le _)

theorem evaluate (u v : Completion) : app CB u ≤ mask v ↔ u ≤ v := by
  rw [maximal_iff]
  have e (h x : Completion) : app (app (app CB u) h) x = app h (app u x) := by
    rw [tran_apply]
    exact comp_apply _ _ _
  simp only [e, annihilator_apply_eq_bot]
  exact ⟨le_of_app_le,fun h _ => app_mono h le_rfl⟩

theorem mask_order (u v : Completion) : mask u ≤ mask v ↔ u ≤ v := by
  rw [mask_iff]
  simp only [mask_at]
  constructor
  · intro he
    apply le_of_app_le
    intro x
    apply annihilator_apply_eq_bot.mp
    by_contra hn
    exact Behavior.bot_ne_top (embedding.injective
      ((he _ x (annihilator_apply_of_le le_rfl)).symm.trans (nonzero hn)))
  intro h a x e
  rw [le_antisymm ((app_mono le_rfl (app_mono h le_rfl)).trans_eq e) (embed_bot_le _),
    app_embed, Behavior.div_bot]

/-- One premise expressing invariance at an arbitrary bound. -/
theorem invariant (u f : Completion) :
    u ≤ app V f ↔ ∀ x, app f x ≤ x → app u x ≤ x := by
  rw [← evaluate, closed_order]
  have e (h x : Completion) : app (app (app CB u) h) x = app h (app u x) := by
    rw [tran_apply]
    exact comp_apply _ _ _
  simp only [e, annihilator_apply_eq_bot]



/-- Replacing maximal pairs by all consistent pairs inside an implication
fails if the premise itself can query the test. -/
theorem partial_gap :
    (∀ x a, app (annihilator x) (app (annihilator x) a) = BOT →
      app (annihilator x) a = BOT) ∧
    ¬ (∀ h x a, app h x = BOT → app h (app h a) = BOT → app h a = BOT) := by
  constructor
  · intro x a he
    apply annihilator_apply_of_le
    by_contra hn
    rw [annihilator_apply_of_not_le hn] at he
    exact hn ((le_embed_top _).trans (annihilator_apply_eq_bot.mp he))
  intro h
  have e := h (Church.atArg BOT) BOT (app K I)
  simp only [Church.atArg_apply, bot_apply, k_apply, identity_apply] at e
  exact Plotkin.idB_ne_bot (embedding.injective (e trivial trivial))


end Hstar.Observation.Completion.Kernel
