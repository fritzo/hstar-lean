module

public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Comparison by recoverable evaluations
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

namespace Samples

/-- A call with parameter p recovers evaluation at x. -/
def Reads (r p x : Completion) := app (app C r) p = app box x

def Points (r x : Completion) := ∃ p, Reads r p x

/-- One unary property of programs. The forward implication needs no assumption. -/
def Exact (r : Completion) := Guards (Points r) r

variable {r f g p x : Completion}

theorem reads_iff : Reads r p x ↔ ∀ t, app (app r t) p = app t x := by
  unfold Reads
  constructor
  · intro e t
    rw [← tran_apply,e,box_at]
  intro e
  apply ext_app
  intro t
  rw [tran_apply,box_at,e]

theorem Reads.atPoint (d : Reads r p x) (h : app r f ≤ app r g) : app f x ≤ app g x := by
  rw [← reads_iff.mp d,← reads_iff.mp d g]
  exact app_mono h le_rfl

theorem of_compare
    (d : ∀ f g, (∀ x, Points r x → app f x ≤ app g x) → app r f ≤ app r g) :
    Exact r :=
  fun f g => ⟨fun h _ u => by obtain ⟨_,p⟩ := u; exact p.atPoint h,d f g⟩

theorem of_subset {D : Completion → Prop} (d : Guards D r)
    (u : ∀ x, D x → Points r x) : Exact r :=
  of_compare fun f g h => (d f g).mpr fun x hx => h _ (u x hx)

theorem identity : Exact I := by
  apply of_compare
  intro f g h
  rw [identity_apply,identity_apply]
  exact le_of_app_le fun x => h x ⟨x,rfl⟩

theorem data {D : Completion → Prop} {e : Completion} (he : Enumerates D e)
    (hs : Selectable D) : Exact (guard e) :=
  of_subset (guard_exact he hs) (select_point he hs)

theorem Exact.compare (h : Exact r) (f g : Completion) :
    app r f = app r g ↔ ∀ x p, Reads r p x → app f x = app g x := by
  constructor
  · exact fun e x p u => le_antisymm (u.atPoint e.le) (u.atPoint e.ge)
  intro e
  exact le_antisymm ((h f g).mpr fun x ⟨p,u⟩ => (e x p u).le)
    ((h g f).mpr fun x ⟨p,u⟩ => (e x p u).ge)

end Samples

end Hstar.Observation.Completion
