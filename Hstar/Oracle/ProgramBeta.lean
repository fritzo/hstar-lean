module

public import Hstar.Oracle.ProgramInterpretation
import Hstar.Oracle.CompletedOrder

/-! # Recovering abstraction at arbitrary arguments

The conversion equations used to change environments already imply
both projections and beta at every element of every interpretation.
Two wiring laws connect this semantics to the proof calculus.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
open Sequent
open Delta (Plain code)

def couple (o : Ops A) (x y : A) := o.ap (o.post .pair x) y

theorem certified_interpretation (k : Certified s) : Interprets concrete s where
  proof h := claim_iff.mp (h.sound k)
  eq h := h.sound k
  ap := DataTerms.value_app
  post _ _ := rfl
  identity := identity_apply
  dot f g x := by
    change app (DataTerms.value _) _ = _
    rw [DataTerms.value_comp,comp_apply]
    rfl
  sub := Merge.point_at
  const f x := by
    change app (DataTerms.value _) _ = _
    rw [DataTerms.value_app]
    exact k_apply ..
  pair x y := ⟨pair x y,by
    change app (DataTerms.value first) _ = _
    rw [Merge.value_first,Shallow.Basis.hd_pair],by
    change app (DataTerms.value second) _ = _
    rw [Merge.value_second,Shallow.Basis.tl_pair]⟩

namespace Interprets
variable (m : Interprets o s)
include m

theorem push_at (f g : Term) (x : A) :
    o.post (push f g) x = couple o (o.post f x) (o.post g x) := by
  rw [push,m.sub,m.dot]
  rfl

variable (d : core b ⊆ s)
include d

theorem convert {x y : Term} (h : code x = code y) (z : A) : o.post x z = o.post y z := by
  rw [m.post,m.post,m.eq (Work.equations d h)]

theorem couple_first (x y : A) : o.post first (couple o x y) = x := by
  obtain ⟨z,i,j⟩ := m.pair x y
  have h := m.convert d (x := first ◆ push first second) (y := first)
    ((basis Plain).hd_push (code first) (code second)) z
  rwa [m.dot,m.push_at,i,j] at h

theorem couple_second (x y : A) : o.post second (couple o x y) = y := by
  obtain ⟨z,i,j⟩ := m.pair x y
  have h := m.convert d (x := second ◆ push first second) (y := second)
    ((basis Plain).tl_push (code first) (code second)) z
  rwa [m.dot,m.push_at,i,j] at h

theorem beta (t : Term) (x y : A) :
    o.ap (o.post (Finite.unc ▹ t) x) y = o.post t (couple o y x) := by
  obtain ⟨z,i,j⟩ := m.pair y x
  have h := m.convert d (x := pointwise ((Finite.unc ▹ t) ◆ second) first)
    (y := t ◆ push first second) (Frame.beta (code t : Plain)) z
  rwa [m.sub,m.dot,m.dot,m.push_at,i,j] at h

end Interprets

/-- Proving a sentence in all interpretations of the current bundle
suffices for a formal deduction, even if later assumptions are added. -/
theorem by_models (d : core b ⊆ s) (j : wiring ⊆ s) {p : Form 0}
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → p.true o) :
    Proves s (claim p) := by
  have := countable
  apply (claim_read d _).mpr
  have c := (reads d).logic
  apply c.trans (c.truth _)
  let t : Form 0 := .eq (.lit .bottom) (.lit .bottom)
  change relation s (t.read lit (lit ∘ Fin.elim0)) _
  apply consequence lit c
  intro w u _
  let _ : Nonempty w.Domain := ⟨w.name (.const (lit .k))⟩
  rw [show u = Fin.elim0 by funext i; exact i.elim0]
  exact h (interprets d j w)

end Hstar.Observation.Completion.Reflection.FirstOrder
