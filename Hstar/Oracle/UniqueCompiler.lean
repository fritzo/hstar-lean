module

public import Hstar.Oracle.ObserverCompiler
public import Hstar.Oracle.StrictDetector
public import Hstar.Oracle.WorkFixedNative
import Hstar.Oracle.ObserverClosure
import Hstar.Oracle.ObserverOrder
import Hstar.Oracle.ProgramInduction

/-! # Reading the signed uniqueness predicate in every program model -/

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
namespace FixedType
open Work.Fixed
local notation "U" => Work.Fixed.native.test
local notation "N" => Work.Fixed.native.reject
local notation "L" => Saturate.l
local notation "R" => Saturate.r

abbrev accepts := @Named.In A .unique statement o
abbrev supports := Named.Fragment .unique
abbrev valid := @Named.Sound A .unique statement o

variable (m : Interprets o s)
include m

theorem yes (f : Term) : accepts (o := o) (U f) ↔ UniquePoint o (o.const f) :=
  (statement_iff f).trans (m.single _)

theorem no (f : Term) : accepts (o := o) (N f) ↔ ¬ UniquePoint o (o.const f) :=
  not_congr (yes m f)

omit m in
theorem eq (f g : Term) : accepts (o := o) (.eq f g) ↔ o.const f = o.const g := Iff.rfl

theorem le (f g : Term) : accepts (o := o) (.le f g) ↔ Below o (o.const f) (o.const g) :=
  m.le ..

theorem nle (f g : Term) : accepts (o := o) (.nle f g) ↔ ¬ Below o (o.const f) (o.const g) :=
  m.nle ..

theorem strict (f : Term) : accepts (o := o) (Work.strict f) ↔
    Below o (o.const f •ₐ lo) lo := m.strict _

theorem closed (h : Observed o) (f : Term) : accepts (o := o) (Work.closed f) ↔
    cl (o.const f) = o.const f := by
  refine (m.closed f).trans ⟨fun k => ?_,fun k => by rw [k]; exact h.idem _⟩
  exact h.antisymm k (h.lift (h.first _))

omit m

structure Base (b : Bool) (s : Bundle) : Prop extends toDetector : Detector.Supports b s where
  names : FixedType.bridges ⊆ s
  law : StrictDetector.law.fact ∈ s

def Checked (v : Bundle) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A} {s : Bundle}, Interprets o s →
    Observed o → Indexed.Induction o → StrictDetector.Holds o →
    ∀ c ∈ v, ∀ σ, Named.Sound .unique statement o (c σ)

def Simple (v : Bundle) := ∀ c ∈ v, ∀ σ, supports (c σ)

theorem compile (r : Base b s) {v : Bundle} (j : Simple v) (e : Checked v) :
    Conservative s v := by
  apply Named.compile .unique statement r.core r.bridges r.names r.wiring j
  exact fun m => e m (r.toDetector.observed m) (r.induction m) (StrictDetector.iff.mp (m.open_eq r.law))

end FixedType
end Hstar.Observation.Completion.Reflection.FirstOrder
