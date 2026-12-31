module

public import Hstar.Oracle.DetectorSigns
import Hstar.Oracle.FirstOrderRequest
import Hstar.Oracle.FirstOrderSeparation
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramInduction

/-! # Deriving principal order tests inside arbitrary models of the proof calculus -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Collection
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP
variable {f g p x y z : A}

structure Interp (o : Ops A) (b : Bool) (s : Bundle) : Prop where
  base : core b ⊆ s
  read : Interprets o s
  obs : Observed o
  signs : Detector.TwoValued o

def Name (o : Ops A) (x p : A) := ∀ y,
  (o.ap p y = o.const BOT ↔ Below o y x) ∧ (o.ap p y = o.const TOP ↔ ¬ Below o y x)

namespace Interp
variable (a : Interp o b s)
include a

theorem distinct : lo ≠ hi := fun i => (a.signs lo).mp (a.obs.zero.trans i) rfl

theorem greatest (x : A) : Below o x hi := by
  by_cases e : x = lo
  · rw [e]; exact a.obs.bottom _
  exact a.obs.trans (a.obs.up a.read _) (((a.signs x).mpr e).symm ▸ a.obs.idem _)

theorem ext (i : ∀ z, z •ₐ x = lo ↔ z •ₐ y = lo) : x = y := by
  by_contra k
  have m := a.read
  have h := a.obs
  have u : o.const D ∘ₐ o.post E x = o.const D ∘ₐ o.post E y := by
    apply h.ext
    intro z
    rw [h.compose,h.compose,m.eval_at a.base,m.eval_at a.base,m.point,m.point]
    by_cases e : z •ₐ x = lo
    · rw [e,(i z).mp e]
    rw [(a.signs _).mpr e,(a.signs _).mpr (mt (i z).mpr e)]
  have j := (apart_iff.mp (m.proof (separation_proof a.base))) _ _ _ u k
  rw [m.point,m.point,(a.signs hi).mpr (Ne.symm a.distinct),h.zero] at j
  exact a.distinct j.symm

theorem order : Below o y x ↔ ∀ z, z •ₐ x = lo → z •ₐ y = lo := by
  have h := a.obs
  constructor
  · exact fun e z i => h.bottom_eq (by
      have j := h.argument z e
      rwa [i] at j)
  intro k
  apply a.ext
  intro z
  refine ⟨fun e => h.bottom_eq ?_,fun e => ?_⟩
  · have i := h.argument z (h.right y x)
    rwa [e] at i
  have i := k (z ∘ₐ o.post .j x)
  rw [h.compose,h.compose] at i
  change z •ₐ (x ⊔ₐ x) = lo → z •ₐ (x ⊔ₐ y) = lo at i
  rw [show x ⊔ₐ x = x from h.idem _,h.comm] at i
  exact i e

theorem witnesses (q : Form (n + 1)) (v : Fin n → A) :
    ∃ p, ∀ f, p •ₐ f = lo ↔ ∀ x, q.holds o (Fin.cases x v) → f •ₐ x = lo :=
  (meaning q v).mp ((Form.close_iff _).mp (a.read.proof (proof a.base q)) v)

theorem principal (x : A) : ∃ p, Name o x p := by
  let q : Form 2 := .eq (.ap (.var 0) (.var 1)) (.lit BOT)
  obtain ⟨p,t⟩ := a.witnesses q (fun _ => x)
  have m := a.read
  have i (y : A) : p •ₐ (o.post E y) = lo ↔ Below o y x := by
    rw [t,a.order]
    exact forall_congr' fun z => by rw [m.eval_at a.base]; rfl
  refine ⟨o.const D ∘ₐ (p ∘ₐ o.const E),fun y => ?_⟩
  rw [a.obs.compose,a.obs.compose,m.point,m.point,a.signs,← i]
  refine ⟨⟨fun j => ?_,fun j => by rw [j,a.obs.zero]⟩,Iff.rfl⟩
  by_contra e
  exact a.distinct (j.symm.trans ((a.signs _).mpr e))

end Interp
end Collection
end Hstar.Observation.Completion.Reflection.FirstOrder
