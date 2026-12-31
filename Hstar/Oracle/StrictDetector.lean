module

public import Hstar.Oracle.UniqueOrder
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction

/-! # A single equation relating strict functions to the detector

A strict program fixes its own support value. The unconditional law
uses a second summand to absorb the case of a non-strict program.
-/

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

namespace StrictDetector
open DataTerms (value)
def law : Equation :=
  ⟨1,.post D (.var 0),Ordered.join (.ap (.var 0) (.post D (.var 0)))
     (.post D (.ap (.var 0) (.lit BOT)))⟩

def Holds (o : Ops A) := ∀ f, o.post D f = Indexed.combine o (o.ap f (o.post D f))
  (o.post D (o.ap f (o.const BOT)))

theorem iff : law.Valid o ↔ Holds o :=
  ⟨fun k f => k (fun _ => f),fun k v => k (v (0 : Fin 1))⟩

theorem model : Holds concrete := by
  intro f
  rw [Ordered.concrete_join]
  change app (embed Behavior.div) f =
    app f (app (embed Behavior.div) f) ⊔ app (embed Behavior.div) (app f (value BOT))
  rw [DataTerms.value_bot]
  by_cases n : f = embed (⊥ : Behavior)
  · rw [n,Complement.div_zero,bot_apply,Complement.div_zero,sup_idem]
  rw [(Complement.div_top _).mpr n]
  by_cases p : app f (embed (⊥ : Behavior)) = embed (⊥ : Behavior)
  · rw [DataPrograms.open_gate p n,sup_eq_left.mpr (le_embed_top _)]
  rw [(Complement.div_top _).mpr p,sup_eq_right.mpr (le_embed_top _)]

theorem sound : Certified [law.fact] :=
  close_ok [law] (fun _ e => (List.mem_singleton.mp e).symm ▸ iff.mpr model)

theorem strict (m : Interprets o s) (h : Observed o) (r : Holds o)
    {f : A} (u : UniquePoint o f) (p : Below o (f •ₐ lo) lo) : f = lo := by
  have e := h.bottom_eq p
  have t := r f
  rw [e,h.zero,h.join_bot] at t
  have k := (u _ t.symm).trans (u _ e).symm
  exact h.bottom_eq (by simpa only [k] using h.up m f)

end StrictDetector
end Hstar.Observation.Completion.Reflection.FirstOrder
