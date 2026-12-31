module

public import Hstar.Oracle.ObserverBackground
public import Hstar.Oracle.ObserverUniverse
import Hstar.Oracle.ObserverAlgebra
import Hstar.Oracle.ProgramInduction

/-! # One closed restriction principle for all observer types -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}

def At (o : Ops A) (f x : A) := ∀ g, Below o (o.ap (o.ap f g) x) (o.ap g x)

def Law (o : Ops A) := ∀ f h k,
  Below o h (o.ap (o.post U f) k) ↔ ∀ x, At o f x → Below o (o.ap h x) (o.ap k x)

def le (x y : Exp n) : Form n := .eq (Ordered.join x y) y

local infixl:65 " ⋆ₑ " => Exp.ap

def ax : Form 0 := .all (.all (.all
  (.iff (le (.var 1) (.post U (.var 2) ⋆ₑ .var 0))
    (.all (.imp (.all (le (.var 4 ⋆ₑ .var 0 ⋆ₑ .var 1) (.var 0 ⋆ₑ .var 1)))
      (le (.var 2 ⋆ₑ .var 0) (.var 1 ⋆ₑ .var 0)))))))

theorem ax_iff : ax.true o ↔ Law o := by
  simp only [ax,Form.true,Form.holds_iff,Form.holds_imp,Form.holds,le]
  rfl

theorem model : Law concrete := by
  intro f h k
  simp only [At,Ordered.concrete_le]
  change h ≤ app (app (DataTerms.value U) f) k ↔
    ∀ x, (∀ g, app (app f g) x ≤ app g x) → app h x ≤ app k x
  rw [Dependent.Domain.Spell.classifier_value,(Dependent.Domain.classify_code _).upper]
  simp only [Dependent.Domain.universal]

theorem certified : Certified [fact ax] :=
  certified_cons (fun _ _ => claim_iff.mpr (ax_iff.mpr model)) Work.nil

theorem recover (m : Interprets o s) (e : fact ax ∈ s) : Law o :=
  ax_iff.mp (m.proof (.fire e (fun _ => .k) (fun _ i => nomatch i)))

structure Model (o : Ops A) : Prop extends Ordered o where
  ext : Extensional o
  law : Law o

namespace Model
variable (a : Model o) (m : Interprets o s)
include a

theorem lift (i : ∀ x, Below o (f •ₐ x) (g •ₐ x)) : Below o f g :=
  a.ext _ _ fun x => (a.distribute ..).trans (i x)

theorem restrict (i : At o f x) (k : A) : Below o (u f •ₐ k •ₐ x) (k •ₐ x) :=
  (a.law f _ k).mp (a.idem _) _ i

theorem rise (f k : A) : Below o k (u f •ₐ k) :=
  (a.law f ..).mpr fun _ _ => a.idem _

theorem apply (i : At o f x) (k : A) : u f •ₐ k •ₐ x = k •ₐ x :=
  a.antisymm (a.restrict i k) (a.ap (a.rise ..) _)

theorem up (f : A) : Below o f (u f) :=
  a.lift fun k => (a.law f ..).mpr fun _ i => i k

theorem at_iff : At o (u f) x ↔ At o f x :=
  ⟨fun i k => a.trans (a.ap (a.ap (a.up _) _) _) (i k),fun i => a.restrict i⟩

theorem included : Below o f (u g) ↔ ∀ x, At o g x → At o f x := by
  constructor
  · intro i x j k
    exact a.trans (a.ap (a.ap i _) _) (a.restrict j k)
  intro i
  exact a.lift fun k => (a.law g ..).mpr fun x j => i x j k

theorem order : Below o (u f) (u g) ↔ Below o f (u g) := by
  rw [a.included,a.included]
  simp only [a.at_iff]

theorem idempotent (f : A) : u (u f) = u f :=
  a.antisymm (a.order.mpr (a.idem _)) (a.up _)

theorem stable (f k : A) : u f •ₐ (u f •ₐ k) = u f •ₐ k :=
  a.antisymm ((a.law f ..).mpr fun x i => by rw [a.apply i]; exact a.restrict i _)
    (a.rise ..)

theorem at_join : At o (f ⊔ₐ g) x ↔ At o f x ∧ At o g x := by
  constructor
  · intro i
    exact ⟨fun k => a.trans (a.ap (a.ap (a.left ..) _) _) (i k),
      fun k => a.trans (a.ap (a.ap (a.right ..) _) _) (i k)⟩
  intro i k
  rw [a.distribute,a.distribute]
  exact a.join_le (i.1 _) (i.2 _)

theorem equal (i : ∀ x, At o f x ↔ At o g x) : u f = u g :=
  a.antisymm (a.order.mpr (a.included.mpr fun x => (i x).mpr))
    (a.order.mpr (a.included.mpr fun x => (i x).mp))

theorem at_circle : At o (u f ∘ₐ u g) x ↔ At o (f ⊔ₐ g) x := by
  rw [a.at_join,← a.at_iff (f := f),← a.at_iff (f := g)]
  constructor
  · intro i
    refine ⟨fun k => ?_,fun k => ?_⟩
    · have j := i k
      rw [a.compose] at j
      exact a.trans (a.ap (a.argument _ (a.rise ..)) _) j
    have j := i k
    rw [a.compose] at j
    exact a.trans (a.ap (a.rise ..) _) j
  intro i k
  rw [a.compose]
  exact a.trans (i.1 _) (i.2 _)

theorem intersection (f g : A) : u (u f ∘ₐ u g) = u (f ⊔ₐ g) :=
  a.equal fun _ => a.at_circle

end Model
end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
