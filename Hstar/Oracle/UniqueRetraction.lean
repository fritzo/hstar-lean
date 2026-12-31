module

public import Hstar.Oracle.UniqueOrder
import Hstar.Oracle.ObserverClosure
import Hstar.Oracle.ObserverMasks
import Hstar.Oracle.ProgramInduction

/-! # Unique points under closure and composition -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "V" => Term.closure
local notation "D" => Term.div
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP

namespace UniquePoint
variable {f x : A} (h : Observed o) (m : Interprets o s) (i : Indexed.Induction o)
include h

theorem of_constant {t : Term} (k : ∀ x, f •ₐ x = o.const t) : UniquePoint o f :=
  fun z e => e.symm.trans ((k z).trans ((k _).symm.trans (h.fixed _).symm))

theorem idempotent (u : UniquePoint o f) (e : f ∘ₐ f = f) (x : A) :
    f •ₐ x = μ f := u _ (by rw [← h.compose,e])

include m

theorem expansive (u : UniquePoint o f) (a : Below o (o.const I) f) :
    μ f = hi := by
  have l := h.ap a hi
  rw [m.point,m.identity] at l
  exact (u hi (h.antisymm (h.greatest m _) l)).symm

include i

theorem extremes (j : Below o (f •ₐ hi) (μ f)) : UniquePoint o f := by
  apply of_le h _ i
  intro x e
  have k := h.argument f (h.greatest m x)
  rw [e] at k
  exact h.trans k j

theorem last (e : Below o hi (μ f)) : UniquePoint o f :=
  extremes h m i (h.trans (h.greatest m _) e)

omit m in
theorem close_at (f x : A) : cl f •ₐ x = x ↔ Below o (f •ₐ x) x := by
  constructor
  · intro e
    have j := h.first f x
    rwa [e] at j
  exact fun a => h.antisymm (h.leastClosure i (h.idem _) a) (h.inflation ..)

omit m in
theorem step (f x : A) : (f ∘ₐ cl f) •ₐ x = x ↔ f •ₐ x = x := by
  rw [h.compose]
  constructor
  · intro e
    have t := h.unfold f x
    rw [e,show Indexed.combine o x x = x from h.idem _] at t
    rwa [t] at e
  intro e
  rw [(close_at h i f x).mpr (by rw [e]; exact h.idem _),e]

omit m in
theorem right (f : A) : UniquePoint o (f ∘ₐ cl f) ↔ UniquePoint o f := by
  have a := step h i f
  exact ⟨fun u x e => (u x ((a _).mpr e)).trans
      (u _ ((a _).mpr (h.fixed _).symm)).symm,
    fun u x e => (u x ((a _).mp e)).trans (u _ ((a _).mp (h.fixed _).symm)).symm⟩

omit m in
theorem left (f : A) : UniquePoint o (cl f ∘ₐ f) ↔ UniquePoint o f :=
  (show UniquePoint o (cl f ∘ₐ f) ↔ UniquePoint o (f ∘ₐ cl f) from
    ⟨rotate h,rotate h⟩).trans (right h i f)

theorem closure (f : A) : UniquePoint o (cl f) ↔ μ f = hi := by
  constructor
  · intro u
    have k (x : A) (e : Below o (f •ₐ x) x) := u _ ((close_at h i f x).mpr e)
    exact (k (μ f) (by rw [← h.fixed]; exact h.idem _)).trans (k hi (h.greatest m _)).symm
  intro e
  have l (x : A) (t : cl f •ₐ x = x) : x = hi := by
    have j := h.least i ((close_at h i _ _).mp t)
    rw [e] at j
    exact h.antisymm (h.greatest m _) j
  exact fun x t => (l x t).trans (l _ (h.fixed _).symm).symm

theorem closed (u : UniquePoint o f) (e : cl f = f) : f = hi := by
  have k := (closure h m i f).mp (by rw [e]; exact u)
  apply h.ext
  intro z
  have a := h.least i (h.invariant f z)
  rw [e,k] at a
  rw [h.top_app]
  exact h.antisymm (h.greatest m _) a

end UniquePoint
end Hstar.Observation.Completion.Reflection.FirstOrder
