module

public import Hstar.Computation
public import Hstar.Algebra
public import Mathlib.Order.BoundedOrder.Basic

/-!
# The concrete observational quotient

Contextual equivalence gives a nontrivial bounded join-semilattice satisfying
S/K computation. Application is monotone, and join in function position
distributes over application. The context lemma in `Hstar.Solvability` adds
order extensionality and supplies the `OrderedAlgebra` instance.
-/

@[expose] public section

namespace Hstar.Observation

theorem join_left (x y : Code) : Less x (.join x y) :=
  HeadLess.contextual (fun args h => (succeeds_join x y args).mpr (Or.inl h))

theorem join_right (x y : Code) : Less y (.join x y) :=
  HeadLess.contextual (fun args h => (succeeds_join x y args).mpr (Or.inr h))

theorem join_self (x : Code) : Equiv (.join x x) x := by
  apply equiv_of_head
  intro args
  simp only [succeeds_join, or_self]

theorem join_le {x y z : Code} (hx : Less x z) (hy : Less y z) : Less (.join x y) z :=
  (((Less.refl .j).app hx).app hy).trans (join_self z).1

theorem join_app (f g x : Code) :
    Equiv (.app (.join f g) x) (.join (.app f x) (.app g x)) := by
  apply equiv_of_head
  intro args
  simp only [succeeds_app, succeeds_join]

instance codeSetoid : Setoid Code where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Behaviors for the concrete, instrumented contextual observations. -/
def Behavior := Quotient codeSetoid

namespace Behavior

def ofCode (t : Code) : Behavior := Quotient.mk codeSetoid t

/-- Every behavior is the class of some code. -/
theorem ofCode_surjective : Function.Surjective ofCode := Quotient.exists_rep

theorem sound {t u : Code} (h : Equiv t u) : ofCode t = ofCode u := Quotient.sound h

theorem equiv_of_eq {t u : Code} (h : ofCode t = ofCode u) : Equiv t u := Quotient.exact h

theorem less_congr {t t' u u' : Code} (ht : Equiv t t') (hu : Equiv u u') :
    Less t u ↔ Less t' u' :=
  ⟨fun h => ht.2.trans (h.trans hu.1), fun h => ht.1.trans (h.trans hu.2)⟩

instance : LE Behavior where
  le x y := Quotient.liftOn₂ x y Less
    (fun _ _ _ _ ht hu => propext (less_congr ht hu))

@[simp] theorem ofCode_le (t u : Code) : ofCode t ≤ ofCode u ↔ Less t u := Iff.rfl

instance : PartialOrder Behavior where
  le_refl x := Quotient.inductionOn x (fun t => Less.refl t)
  le_trans x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => Less.trans)
  le_antisymm x y := Quotient.inductionOn₂ x y (fun _ _ hxy hyx => sound ⟨hxy, hyx⟩)

def app (x y : Behavior) : Behavior := Quotient.map₂ Code.app
  (fun {f g} (hf : Equiv f g) {x y} (hx : Equiv x y) => hf.app hx) x y

@[simp] theorem app_ofCode (f x : Code) :
    app (ofCode f) (ofCode x) = ofCode (.app f x) := rfl

theorem app_mono {f g x y : Behavior} (hf : f ≤ g) (hx : x ≤ y) :
    app f x ≤ app g y := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  induction x using Quotient.inductionOn with | h x
  induction y using Quotient.inductionOn with | h y
  exact Less.app hf hx

instance : CombinatoryAlgebra Behavior where
  app := app
  s := ofCode .s
  k := ofCode .k
  j := ofCode .j
  app_s f g x := by
    induction f using Quotient.inductionOn with | h f
    induction g using Quotient.inductionOn with | h g
    induction x using Quotient.inductionOn with | h x
    exact sound (RootStep.s f g x).equiv
  app_k x y := by
    induction x using Quotient.inductionOn with | h x
    induction y using Quotient.inductionOn with | h y
    exact sound (RootStep.k x y).equiv

instance : SemilatticeSup Behavior where
  sup x y := app (app (ofCode .j) x) y
  le_sup_left x y := Quotient.inductionOn₂ x y join_left
  le_sup_right x y := Quotient.inductionOn₂ x y join_right
  sup_le x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => join_le)

@[simp] theorem sup_ofCode (x y : Code) :
    ofCode x ⊔ ofCode y = ofCode (.join x y) := rfl

instance : Bot Behavior := ⟨ofCode .bot⟩
instance : Top Behavior := ⟨ofCode .top⟩

instance : BoundedOrder Behavior where
  bot_le x := Quotient.inductionOn x bot_le
  le_top x := Quotient.inductionOn x le_top

theorem bot_ne_top : (⊥ : Behavior) ≠ ⊤ := by
  intro h
  exact not_converges_bot ((equiv_of_eq h).2 .hole converges_top)

instance : Nontrivial Behavior := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

theorem sup_app (f g x : Behavior) : app (f ⊔ g) x = app f x ⊔ app g x := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  induction x using Quotient.inductionOn with | h x
  exact sound (join_app f g x)

theorem denote_eq (t : Term) : (Algebra.denote t : Behavior) = ofCode (.ofTerm t) := by
  induction t with
  | s => rfl
  | k => rfl
  | j => rfl
  | app _ _ ihf ihx => exact congrArg₂ app ihf ihx

end Behavior
end Hstar.Observation
