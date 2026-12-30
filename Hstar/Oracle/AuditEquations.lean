module

public import Hstar.Oracle.FiniteEquations
import Hstar.Oracle.AuditPrograms

/-! # Checking all eighteen conversion schemes without an observation model
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Hstar.Observation.Completion.Reflection.Finite (Alphabet unc bin)
open Hstar.Observation.Completion.Reflection.Formal (first second pointwise push)
open Hstar.Observation.Completion.Shallow (Splits)
open Hstar.Observation.Completion.DataTerms (shift curry dispatch)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

structure Base (D : Type*) [CombinatoryAlgebra D] : Prop where
  ext : ∀ {x y : D}, (∀ z, x ⬝ z = y ⬝ z) → x = y
  bot : ∀ z : D, (Algebra.denote .bottom : D) ⬝ z = Algebra.denote .bottom

structure Laws (D : Type*) [CombinatoryAlgebra D] (a : Alphabet) : Prop extends Base D where
  top : ∀ x : D, Algebra.denote .top ⬝ x = Algebra.denote .top
  seed : (Algebra.denote a.k : D) ⬝ Algebra.denote a.z = Algebra.denote .k
  next : ∀ x : D, Algebra.denote a.k ⬝ (Algebra.denote a.s ⬝ x) = Algebra.denote .inr ⬝ x
  extra : ∀ {x y}, a.extra x y → (Algebra.denote x : D) = Algebra.denote y

theorem base (h : Base D) {x y : Term} (d : Formal.Converts x y) : v(x) = v(y) := by
  induction d with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j
  | zero => exact h.bot _
  | left | right | assoc | distribute | constant | fst | snd | drop | zeroComp =>
    apply h.ext
    intro p
    simp only [compose,shared,pushed,fst_at,snd_at,act,Algebra.identity_apply,
      Algebra.k_apply,h.bot]

variable {a : Alphabet}

theorem inspect (a : Alphabet) (f : Term) (x : D) :
    v(a.inspect f) ⬝ x = v(a.k) ⬝ x ⬝ v(.bottom) ⬝ v(f) := by
  simp only [Finite.Alphabet.inspect,DataTerms.cases,compose,act,Algebra.c_apply,
    Algebra.identity_apply]

theorem previous (a : Alphabet) (p x : D) :
    v(a.prev) ⬝ p ⬝ x = v(a.k) ⬝ x ⬝ v(.bottom) ⬝ p := by
  simp only [Finite.Alphabet.prev,shift,compose,act,Algebra.c_apply,Algebra.b_apply,dispatch_at]

theorem fold_at (a : Alphabet) (f g p x : D) :
    v(a.fold) ⬝ f ⬝ g ⬝ p ⬝ x = v(a.k) ⬝ x ⬝ (f ⬝ p) ⬝
      (v(.b) ⬝ (v(.c) ⬝ g ⬝ p) ⬝ (v(a.fold) ⬝ f ⬝ g ⬝ p)) := by
  have u : v(a.fold) = v(Splits.stepTerm) ⬝ v(a.k) ⬝ v(a.fold) :=
    unfold_fixed (v(Splits.stepTerm) ⬝ v(a.k))
  conv_lhs => rw [u,step_at]

theorem equations (h : Laws D a) {x y : Term} (d : Finite.Converts a x y) :
    v(x) = v(y) := by
  induction d with
  | extra e => exact h.extra e
  | base e => exact base h.toBase e
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact congrArg₂ Algebra.app i j
  | under =>
    apply h.ext
    intro p
    apply h.ext
    intro y
    rw [compose,act,unc_at,act,unc_at,compose,pushed,compose,fst_at,snd_at]
  | beta =>
    apply h.ext
    intro p
    rw [shared,compose,act,unc_at,compose,pushed]
  | tagSeed | tagNext | cancel =>
    apply h.ext
    intro p
    simp only [compose,inspect,act,Algebra.k_apply,h.seed,h.next,inj,Algebra.identity_apply,h.top]
  | previous =>
    apply h.ext
    intro p
    simp only [shared,compose,previous,h.next,inj,Algebra.identity_apply]
  | seed =>
    apply h.ext
    intro p
    rw [binary,act,act,act,Algebra.k_apply,fold_at,h.seed,Algebra.k_apply,compose]
  | next =>
    apply h.ext
    intro p
    rw [binary,act,act,compose,fold_at,h.next,inj,Algebra.b_apply,Algebra.c_apply,
      binary,binary,act,act]

end Hstar.Observation.Completion.Reflection.Audit
