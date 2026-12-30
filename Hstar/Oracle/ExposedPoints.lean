module

public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.BinaryGeneration

/-! # Retracting the exposed points of an enumeration
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)

variable {D : Set Completion} {e x f k p : Completion}

/-- A partial selector may also respond to points strictly below x. -/
def Marks (D : Set Completion) (x p : Completion) :=
  app p x = I ∧ ∀ y ∈ D, ¬ y ≤ x → app p y = BOT

def exposed (D : Set Completion) : Set Completion := {x ∈ D | ∃ p, Marks D x p}

theorem Marks.selects (hp : Marks D x p) (he : Enumerates D e) (hx : x ∈ D) :
    select e p = app box x := by
  obtain ⟨yes,no⟩ := hp
  apply ext_app
  intro u
  rw [select_at he,box_at]
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le ⟨x,hx⟩ ?_)
  · by_cases l : y.val ≤ x
    · have h := app_mono (app_mono (le_refl p) l) (app_mono (le_refl u) l)
      rwa [yes,identity_apply] at h
    rw [no _ y.property l,bot_apply]
    exact embed_bot_le _
  change app u x ≤ app (app p x) (app u x)
  rw [yes,identity_apply]

theorem selectable_iff_exposed : Selectable D ↔ D ⊆ exposed D := by
  constructor
  · intro h x hx
    obtain ⟨p,a,b⟩ := h x hx
    exact ⟨hx,p,a,fun y hy ne => b y hy (fun k => ne k.le)⟩
  intro h
  apply (selectable_iff (boxes_enumerates D)).mpr
  intro x hx
  obtain ⟨p,hp⟩ := (h hx).2
  exact ⟨_,hp.selects (boxes_enumerates D) hx⟩

/-- The only algebraic equation used below. -/
def RoundTrip (e f k : Completion) := app (guard e) (comp k f) = app (guard e) I

theorem RoundTrip.atPoint (h : RoundTrip e f k) (he : Enumerates D e)
    (hx : x ∈ exposed D) : app k (app f x) = x := by
  obtain ⟨m,p,a⟩ := hx
  have b := a.selects he m
  have u := congrArg (fun g => app g p) h
  change app (app (guard e) _) _ = app (app (guard e) _) _ at u
  have ev (t : Completion) : app (app (guard e) t) p = app t x := by
    have j := congrArg (fun q => app q t) b
    rwa [select,tran_apply,box_at] at j
  rwa [ev,ev,comp_apply,identity_apply] at u

theorem RoundTrip.transfer (h : RoundTrip e f k) (he : Enumerates D e)
    (hx : x ∈ exposed D) : app f x ∈ exposed (app f '' D) := by
  obtain ⟨m,p,a⟩ := hx
  refine ⟨⟨x,m,rfl⟩,comp p k,?_,?_⟩
  · rw [comp_apply,h.atPoint he ⟨m,p,a⟩,a.1]
  rintro _ ⟨y,hy,rfl⟩ ne
  have b := congrArg (fun g => app g (comp (app C p) (annihilator x))) h
  change app (app (guard e) (comp k f)) _ = app (app (guard e) I) _ at b
  rw [guard_apply,guard_apply,he _,he _] at b
  simp only [subs_apply,comp_apply,tran_apply,identity_apply] at b
  have l : app (app p (app k (app f y))) (app (annihilator x) y) ≤
      ⨆ u : {u // D u}, app (app p u.val) (app (annihilator x) u.val) := by
    rw [← b]
    exact le_iSup_of_le ⟨y,hy⟩ le_rfl
  have q := l.trans (show (⨆ u : {u // D u}, app (app p u.val) (app (annihilator x) u.val))
      ≤ BOT from iSup_le fun u => by
    by_cases w : u.val ≤ x
    · have v := app_mono (le_refl p) w
      rw [a.1] at v
      rw [annihilator_apply_of_le w]
      exact (app_mono v (le_refl BOT)).trans_eq (identity_apply _)
    rw [a.2 _ u.property w,bot_apply])
  rw [annihilator_apply_of_not_le (fun w => ne (app_mono le_rfl w))] at q
  rw [comp_apply]
  exact le_antisymm (bot_of_top q) (embed_bot_le _)

end Hstar.Observation.Completion.Generation.Layer
