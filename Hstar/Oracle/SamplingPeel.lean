module

public import Hstar.Oracle.SamplingDeflation
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SamplingPacking

/-! # Postcomposition and a single test for restrictions below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

namespace Deflation

local notation "B" => embed (Algebra.denote Term.b)
local notation "W" => embed (Algebra.denote Term.w)

def pad := app B K
def peel (p : Completion) := comp W (comp p pad)
def Spanned (p : Completion) := p = ⨆ a : {a // sample a ≤ p}, sample a.val

theorem pad_at (f x : Completion) : app (app pad f) x = app K (app f x) :=
  comp_apply ..

theorem peel_at (p f x : Completion) :
    app (app (peel p) f) x = app (app (app p (app pad f)) x) x := by
  rw [peel,comp_apply,copy_apply,comp_apply]

variable {p q : Completion}

theorem peel_mono (d : p ≤ q) : peel p ≤ peel q :=
  comp_mono le_rfl (comp_mono d le_rfl)

theorem peel_arrow (a b c : EtaProjection) :
    peel (piece (.arrow a (.arrow b c))) = piece (.arrow a c) := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  rw [peel_at,arrow,arrow,pad_at,k_apply,arrow]

theorem arrow_mono {a b c : EtaProjection} (u : piece b ≤ piece c) :
    piece (.arrow a b) ≤ piece (.arrow a c) := by
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  rw [arrow,arrow]
  exact app_mono u le_rfl

theorem expose (u : peel p ≤ p) (a b : EtaProjection) (e : b.topFlag = true)
    (d : piece (.arrow a b) ≤ p) : sample a ≤ p := by
  induction b with
  | bot => contradiction
  | identity => exact d
  | arrow b c _ ih =>
    apply ih e
    rw [← peel_arrow a b c]
    exact (peel_mono d).trans u
  | join b c l r =>
    change (b.topFlag || c.topFlag) = true at e
    rw [Bool.or_eq_true] at e
    have w : piece (.join b c) = piece b ⊔ piece c := embed_sup ..
    rcases e with h|h
    · exact l h ((arrow_mono (le_sup_left.trans w.ge)).trans d)
    · exact r h ((arrow_mono (le_sup_right.trans w.ge)).trans d)

theorem span (d : p ≤ I) (u : peel p ≤ p) : Spanned p :=
  le_antisymm (below d (fun a b e v =>
    le_iSup (fun a : {a // sample a ≤ p} => sample a.val) ⟨a,expose u a b e v⟩))
    (iSup_le fun a => a.property)

theorem read (d : p ≤ I) {a : EtaProjection} (e : sample a ≤ p) (x : Completion) :
    Domain p (app (piece a) x) := by
  apply domain_iff.mpr
  intro f
  refine le_antisymm (app_mono ((app_mono d le_rfl).trans_eq (identity_apply f)) le_rfl) ?_
  have h := app_mono (app_mono e (le_refl f)) (le_refl (app (piece a) x))
  rwa [atSample,idem] at h

theorem Spanned.le (u : Spanned p) : p ≤ I :=
  (show p = _ from u).le.trans (iSup_le fun a => bound (.arrow a.val .identity))

theorem Spanned.restrict (u : Spanned p) : Restriction p := by
  intro f g
  refine ⟨fun e _ v => Reads.atPoint v e,fun h => ?_⟩
  apply le_of_app_le
  intro x
  have w := u.le
  conv_lhs => rw [show p = _ from u,iSup_app_left,iSup_app_left]
  refine iSup_le fun a => ?_
  rw [atSample]
  apply (h _ (read w a.property x)).trans
  rw [← atSample]
  exact app_mono (app_mono a.property le_rfl) le_rfl

theorem commute (u : Spanned p) : comp p pad = comp pad p := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  apply ext_app
  intro y
  rw [comp_apply,comp_apply,pad_at,k_apply,show p = _ from u]
  simp only [iSup_app_left,atSample,pad_at,k_apply]

theorem peel_le (h : comp p pad ≤ comp pad p) : peel p ≤ p := by
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  have u := app_mono (app_mono (app_mono h (le_refl f)) (le_refl x)) (le_refl x)
  rw [peel_at]
  rwa [comp_apply,comp_apply,pad_at,k_apply] at u

theorem pad_le (d : p ≤ I) (h : Post p) : comp p pad ≤ comp pad p := by
  apply le_of_app_le
  intro f
  rw [comp_apply,comp_apply]
  change app p (comp K f) ≤ comp K (app p f)
  rw [← h]
  exact (app_mono d le_rfl).trans_eq (identity_apply _)

theorem restriction_iff (d : p ≤ I) : Restriction p ↔ comp p pad ≤ comp pad p :=
  ⟨fun h => pad_le d h.subst.post,fun u => (span d (peel_le u)).restrict⟩

theorem post_iff (d : p ≤ I) : Post p ↔ Restriction p :=
  ⟨fun h => (restriction_iff d).mpr (pad_le d h),fun h => h.subst.post⟩

theorem peel_iff (d : p ≤ I) : peel p ≤ p ↔ Restriction p :=
  ⟨fun h => (span d h).restrict,fun u => peel_le ((restriction_iff d).mp u)⟩

theorem spanned_iff : Spanned p ↔ p ≤ I ∧ Restriction p :=
  ⟨fun u => ⟨u.le,u.restrict⟩,fun ⟨h,e⟩ => span h ((peel_iff h).mpr e)⟩

end Deflation

end Samples

end Hstar.Observation.Completion
