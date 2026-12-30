module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback
public import Hstar.A.CompletedPairs
public import Hstar.Oracle.SamplingDeflation

/-! # The output of a map below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

namespace Deflation
local notation "B" => embed (Algebra.denote Term.b)
local notation "S" => embed (Algebra.denote Term.s)

def out (p : Completion) := app (app S (comp p K)) I
def retain (p : Completion) := app B (out p)

variable {p q : Completion}

theorem out_at (p y : Completion) : app (out p) y = app (app p (app K y)) y := by
  rw [out,subs_apply,comp_apply,identity_apply]

theorem out_le (d : p ≤ I) : out p ≤ I := by
  apply le_of_app_le
  intro y
  rw [out_at,identity_apply]
  have u := app_mono (app_mono d (le_refl (app K y))) (le_refl y)
  rwa [identity_apply,k_apply] at u

theorem out_arrow (a b : EtaProjection) : out (piece (.arrow a b)) = piece b := by
  apply ext_app
  intro x
  rw [out_at,arrow,k_apply]

theorem out_mono (e : p ≤ q) : out p ≤ out q :=
  app_mono (app_mono le_rfl (comp_mono e le_rfl)) le_rfl

theorem retain_at (p f x : Completion) :
    app (app (retain p) f) x = app (out p) (app f x) := comp_apply ..

theorem retain_le (d : p ≤ I) : retain p ≤ I := by
  apply le_of_app_le
  intro f
  rw [identity_apply]
  apply le_of_app_le
  intro x
  rw [retain_at]
  exact (app_mono (out_le d) le_rfl).trans_eq (identity_apply _)

/-- At constant functions the argument supplied to the result of p is immaterial. -/
theorem const_at (d : p ≤ I) (y t : Completion) :
    app (app p (app K y)) t = app (out p) y := by
  let D := {a // piece a ≤ p}
  have e : p = ⨆ a : D, piece a.val :=
    le_antisymm (dense d (fun a u => le_iSup (fun a : D => piece a.val) ⟨a,u⟩))
      (iSup_le fun a => a.property)
  rw [out_at,e]
  simp only [iSup_app_left]
  apply iSup_congr
  rintro ⟨a,u⟩
  change app (app (piece a) (app K y)) t = app (app (piece a) (app K y)) y
  clear u
  induction a with
  | bot => simp only [show piece .bot = BOT from rfl,bot_apply]
  | identity => simp only [show piece .identity = I from rfl,identity_apply,k_apply]
  | arrow a b _ _ => rw [arrow,k_apply,arrow,k_apply]
  | join a b ha hb =>
    rw [show piece (.join a b) = piece a ⊔ piece b from embed_sup ..]
    simp only [sup_app,ha,hb]

theorem constant (d : p ≤ I) (y : Completion) : app p (app K y) = app K (app (out p) y) := by
  apply ext_app
  intro t
  rw [const_at d,k_apply]

theorem out_comp (d : p ≤ I) (e : q ≤ I) : out (comp p q) = comp (out p) (out q) := by
  apply ext_app
  intro y
  rw [out_at,comp_apply,constant e,const_at d,comp_apply]

theorem out_sup (p q : Completion) : out (p ⊔ q) = out p ⊔ out q := by
  apply ext_app
  intro y
  simp only [out_at,sup_app]

theorem retain_extensive (d : p ≤ I) : p ≤ retain p := by
  apply dense d
  intro a
  induction a with
  | bot => exact fun _ => embed_bot_le _
  | identity =>
    intro u
    have e := out_mono u
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    rw [show piece .identity = I from rfl,identity_apply,retain_at]
    have h := app_mono e (le_refl (app f x))
    rwa [show piece .identity = I from rfl,out_at,identity_apply,k_apply] at h
  | arrow a b _ _ =>
    intro u
    have e := out_mono u
    rw [out_arrow] at e
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    rw [arrow,retain_at]
    exact app_mono e (app_mono le_rfl (lower a x))
  | join a b ha hb =>
    rw [show piece (.join a b) = piece a ⊔ piece b from embed_sup ..]
    exact fun u => sup_le (ha (le_sup_left.trans u)) (hb (le_sup_right.trans u))

theorem out_post (q : Completion) : out (app B q) = q := by
  apply ext_app
  intro x
  rw [out_at]
  change app (comp q _) x = _
  rw [comp_apply,k_apply]

theorem retain_le_iff (d : p ≤ I) : p ≤ app B q ↔ out p ≤ q :=
  ⟨fun h => (out_mono h).trans_eq (out_post q),
   fun h => (retain_extensive d).trans (app_mono le_rfl h)⟩

theorem retain_comp (d : p ≤ I) (e : q ≤ I) :
    retain (comp p q) = comp (retain p) (retain q) := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  rw [comp_apply,retain_at,retain_at,retain_at,out_comp d e,comp_apply]

theorem retain_sup (p q : Completion) : retain (p ⊔ q) = retain p ⊔ retain q := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  simp only [retain_at,out_sup,sup_app]

end Deflation

end Samples

end Hstar.Observation.Completion
