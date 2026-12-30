module

public import Hstar.Oracle.DiagonalTest
public import Hstar.Oracle.DiagonalGuard
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Certificates, point selectors and tables of arbitrary values

A completed diagonal exists precisely when each point has a selector
returning identity there and bottom elsewhere. Equivalently, every
assignment of completed values to the carrier is realized on it by a
single completed program.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
variable {D : Completion → Prop} {s : Completion}

theorem live_below {p x : Completion} (h : app p x ≠ BOT) :
    ∃ b : Below p, app (embed b.val) x ≠ BOT := by
  by_contra! dead
  apply h
  rw [← iSup_embed_below p,iSup_app_left]
  exact le_antisymm (iSup_le fun b => (dead b).le) (embed_bot_le _)

theorem certified_iff : Certified D s ↔ Reflection.Finite.Diagonal D s := by
  constructor
  · intro h x hx
    exact ⟨h.1 x hx,fun _ hy ne => h.off hx hy ne.symm⟩
  intro h
  refine ⟨fun x hx => (h x hx).1,fun x y hx hy => ?_⟩
  by_cases e : y = x
  · rw [e,(h x hx).1,identity_apply]
    exact ⟨rfl,rfl⟩
  rw [(h x hx).2 y hy e,bot_apply]
  refine ⟨rfl,ext_app fun t => ?_⟩
  rw [comp_apply,comp_apply,bot_apply,bot_apply]

/-- Non-bottom on the diagonal and bottom off it. -/
def Detects (D : Completion → Prop) (s : Completion) :=
  ∀ x y, D x → D y → (app (app s x) y = BOT ↔ x ≠ y)

theorem Certified.detects (h : Certified D s) : Detects D s := by
  intro x y i j
  refine ⟨?_,h.off i j⟩
  rintro e rfl
  rw [h.1 _ i] at e
  exact Plotkin.idB_ne_bot (embedding.injective e)

theorem Detects.isolated (h : Detects D s) : Isolated D := by
  apply isolated_of_singletons
  intro x hx
  exact ⟨app s x,fun y hy => (h x y hx hy).trans ne_comm⟩

theorem Certified.selectable (h : Certified D s) : Selectable D :=
  (certified_iff.mp h).selectable

/-- Interpolation of arbitrary completed values on a carrier. -/
def Tables (D : Completion → Prop) :=
  ∀ f : {x // D x} → Completion, ∃ t, ∀ x, app t x.val = f x

theorem tables_of_selectable (h : Selectable D) : Tables D := by
  choose p on off using fun x : {x // D x} => h x.val x.property
  intro f
  refine ⟨⨆ i, comp (app box (f i)) (p i),fun x => ?_⟩
  simp only [iSup_app_left,comp_apply,box_at]
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le x ?_)
  · by_cases e : x = i
    · rw [e,on,identity_apply]
    rw [off i x.val x.property (fun d => e (Subtype.ext d)),bot_apply]
    exact embed_bot_le _
  rw [on,identity_apply]

theorem selectable_iff_tables : Selectable D ↔ Tables D := by
  refine ⟨tables_of_selectable,fun h x hx => ?_⟩
  classical
  obtain ⟨t,e⟩ := h fun y => if y.val = x then I else BOT
  exact ⟨t,(e ⟨x,hx⟩).trans (ite_eq_left rfl),fun y hy ne => (e ⟨y,hy⟩).trans (ite_eq_right ne)⟩

theorem exists_iff : (∃ s, Certified D s) ↔ Selectable D := by
  refine ⟨fun ⟨_,h⟩ => h.selectable,fun h => ?_⟩
  choose p on off using fun x : {x // D x} => h x.val x.property
  obtain ⟨s,e⟩ := tables_of_selectable h p
  refine ⟨s,certified_iff.mpr fun x hx => ?_⟩
  rw [show app s x = _ from e ⟨x,hx⟩]
  exact ⟨on _,off ⟨x,hx⟩⟩

theorem exists_iff_tables : (∃ s, Certified D s) ↔ Tables D :=
  exists_iff.trans selectable_iff_tables

end Hstar.Observation.Completion.Diagonal
