module

public import Hstar.Oracle.GuardedLayers
public import Hstar.Oracle.LayerScanProduct
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.DiagonalTest
import Hstar.Oracle.DiagonalSelectors

/-! # Lifting comparison through one constructor layer

A partial comparison can already test some rows against the whole
carrier. This asymmetric invariant lets the recursive argument use
induction on just the first input.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation Generation.Layer DataPrograms
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

def Matches (X D : Set Completion) (s : Completion) :=
  ∀ x ∈ X, app (app s x) x = I ∧ ∀ y ∈ D, y ≠ x → app (app s x) y = BOT

def Lifts (F : Family) (u : Completion) :=
  ∀ ⦃X D s⦄, Matches X D s → Matches (F X) (F D) (app u s)

variable {X Y D E : Set Completion} {p q : Completion}

theorem matches_iff : Matches D D p ↔ Certified D p :=
  certified_iff.symm

theorem Matches.sum (i : Matches X D p) (j : Matches Y E q) :
    Matches (plus X Y) (plus D E) (sumTest p q) := by
  rintro _ (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
  · rw [sumTest_left]
    refine ⟨by rw [Trees.cases_leaf,(i x hx).1],?_⟩
    rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩) ne
    · rw [Trees.cases_leaf,(i x hx).2 u hu (fun e => ne (e ▸ rfl))]
    rw [cases_right,bot_apply]
  rw [sumTest_right]
  refine ⟨by rw [cases_right,(j y hy).1],?_⟩
  rintro _ (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩) ne
  · rw [Trees.cases_leaf,bot_apply]
  rw [cases_right,(j y hy).2 v hv (fun e => ne (e ▸ rfl))]

theorem Matches.product (i : Matches X D p) (j : Matches Y E q) :
    Matches (times X Y) (times D E) (app (app pairTest p) q) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨by rw [pairTest_at,(i x hx).1,(j y hy).1,identity_apply],?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩ ne
  rw [pairTest_at]
  by_cases e : u = x
  · subst u
    rw [(i x hx).1,identity_apply,(j y hy).2 v hv (fun t => ne (t ▸ rfl))]
  rw [(i x hx).2 u hu e,bot_apply]

theorem Certified.sum (i : Certified D p) (j : Certified E q) :
    Certified (plus D E) (sumTest p q) :=
  matches_iff.mp ((matches_iff.mpr i).sum (matches_iff.mpr j))

theorem Certified.product (i : Certified D p) (j : Certified E q) :
    Certified (times D E) (app (app pairTest p) q) :=
  matches_iff.mp ((matches_iff.mpr i).product (matches_iff.mpr j))

end Hstar.Observation.Completion.Diagonal
