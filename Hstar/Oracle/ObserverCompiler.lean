module

public import Hstar.Oracle.ConservativeStages
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.ObserverOrder
public import Hstar.Oracle.WorkSupportGround
import Hstar.Oracle.ProgramInduction

/-! # A theory for eliminating detector shortcuts -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "Y" => Term.leastFixedPoint
local notation "V" => Term.closure
local notation "D" => Term.div
local notation "I" => Term.identity
local notation "J" => Indexed.combine
variable {A : Type} {o : Ops A} {s : Bundle}

open Work.Signed
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "M" => Fusion.maskTerm
local notation "T" => Support.detector
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixr:55 " ⊔ₐ " => Indexed.combine o
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "d" => o.const D
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y

namespace Interprets
variable (m : Interprets o s)
include m

theorem shrink {t : Bundle} (a : t ⊆ s) : Interprets o t :=
  { m with proof := fun k => m.proof (Signed.lift a k)
           eq := fun k => m.eq (Signed.lift a k) }

theorem detect (f : A) : o.post T f = d ∘ₐ f := by
  rw [m.post T,Support.detector,m.invoke]
  rfl

theorem left (f : A) : o.post L f = cl f ∘ₐ f := by
  rw [Saturate.l,m.sub,m.dot,m.identity]
  rfl

theorem right (f : A) : o.post R f = f ∘ₐ cl f := by
  rw [Saturate.r,m.sub]
  rfl

theorem mask (f : A) : o.post M f = o.post .j (d ∘ₐ f) := by
  rw [Fusion.maskTerm,m.dot]
  exact congrArg (o.post .j) (m.detect f)

theorem nle (x y : Term) :
    NativeLaw.TrueIn o (.nle x y) ↔ ¬ Below o (o.const x) (o.const y) :=
  not_congr (m.le x y)

theorem closed (x : Term) :
    NativeLaw.TrueIn o (Work.closed x) ↔ Below o (cl (o.const x)) (o.const x) := by
  change NativeLaw.TrueIn o (.le (V ▹ x) x) ↔ _
  rw [m.le,m.invoke]

end Interprets

namespace Observed
variable (h : Observed o) (m : Interprets o s) (i : Indexed.Induction o)
include h m

theorem mask_order (f g : A) :
    Below o (o.post M g) (o.post M f) ↔ Below o g (d ∘ₐ f) := by
  rw [m.mask,m.mask]
  constructor
  · intro k
    have a := h.ap k (o.const BOT)
    change Below o ((d ∘ₐ g) ⊔ₐ o.const BOT) ((d ∘ₐ f) ⊔ₐ o.const BOT) at a
    rw [h.join_bot,h.join_bot] at a
    exact h.trans (h.above m g) a
  intro k
  rw [m.post .j,m.post .j]
  apply h.argument
  apply h.lift
  intro x
  have a := h.argument d (h.ap k x)
  rwa [← h.compose,← h.compose,h.repeatD m] at a

end Observed

namespace Detector

def theory (b : Bool) := Acceleration.theory b ++ Observed.extra

theorem sound (b : Bool) : Certified (theory b) :=
  (Acceleration.sound b).append Observed.sound

theorem includes (b : Bool) : Acceleration.theory b ⊆ theory b :=
  fun _ k => List.mem_append_left _ k

structure Supports (b : Bool) (s : Bundle) : Prop extends Acceleration.Supports b s where
  extra : Observed.extra ⊆ s

variable {b : Bool}

theorem supports (b : Bool) : Supports b (theory b) := by
  have k := Acceleration.supports b
  refine ⟨⟨List.Subset.trans k.core (includes b),List.Subset.trans k.wiring (includes b),
    List.Subset.trans k.bridges (includes b),List.Subset.trans k.equations (includes b),
    fun m => k.induction (m.shrink (includes b))⟩,fun _ j => List.mem_append_right _ j⟩

theorem Supports.observed (u : Supports b s) (m : Interprets o s) : Observed o :=
  Observed.recover m (u.order m) u.extra

theorem compile {w : Bundle} (u : Supports b s) (k : ∀ c ∈ w, ∀ σ, Native.Fragment (c σ))
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      Observed o → Indexed.Induction o → ∀ c ∈ w, ∀ σ, NativeLaw.SoundIn o (c σ)) :
    Conservative s w :=
  NativeLaw.compile u.core u.wiring u.bridges k fun m => h m (u.observed m) (u.induction m)

end Detector
end Hstar.Observation.Completion.Reflection.FirstOrder
