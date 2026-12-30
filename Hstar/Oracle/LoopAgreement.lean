module

public import Hstar.Oracle.LoopStream
public import Hstar.Oracle.CompletedInduction
public import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A callback stream depends only on the visited data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite (Alphabet)
open DataTerms Generation
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

/-- Local structure used to transport finite computation lemmas. -/
@[instance_reducible] def algebra : CombinatoryAlgebra Completion where
  app := app
  s := value .s
  k := value .k
  j := value .j
  app_s := subs_apply
  app_k := k_apply

theorem denote (t : Term) : @Algebra.denote Completion algebra t = value t := by
  induction t with
  | app f x ih il => rw [value_app,← ih,← il]; rfl
  | _ => rfl

def layer (dec : Term) (z s : Completion) := app (app (app (value step) (value dec)) z) s

theorem layer_at (dec : Term) (z s r f x : Completion) :
    app (app (app (layer dec z s) r) f) x =
      app (app (app (value dec) x) (app f z)) (app r (comp f s)) := by
  let _ := algebra
  have e := step_at (value dec) z s r f x
  rw [denote,denote] at e
  exact e

theorem scan_value (dec : Term) (z s : Completion) :
    app (app (value (scan dec)) z) s = app Y (layer dec z s) := by
  let _ := algebra
  have e := scan_at dec z s
  simp only [denote] at e
  exact e

theorem stream_at (dec : Term) (z s f x : Completion) :
    let r := app (app (value (scan dec)) z) s
    app (app r f) x = app (app (app (value dec) x) (app f z)) (app r (comp f s)) := by
  let _ := algebra
  have e := unfold_at dec z s f x
  simp only [denote] at e
  exact e

variable {z s f g : Completion}

def Agree (z s f g : Completion) := ∀ i, app f (run z s i) = app g (run z s i)

theorem Agree.tail (a : Agree z s f g) : Agree z s (comp f s) (comp g s) := by
  intro n
  rw [comp_apply,comp_apply]
  exact a (n+1)

theorem Agree.finite (a : Agree z s f g) (dec : Term) (n : ℕ) :
    app (iter (layer dec z s) n) f = app (iter (layer dec z s) n) g := by
  induction n generalizing f g with
  | zero => rw [iter,bot_apply,bot_apply]
  | succ n ih =>
    apply ext_app
    intro x
    rw [iter,layer_at,layer_at,show app f z = app g z from a 0,ih a.tail]

theorem Agree.stream (a : Agree z s f g) (dec : Term) :
    let r := app (app (value (scan dec)) z) s
    app r f = app r g := by
  dsimp only
  rw [scan_value]
  have side (x y : Completion) (b : Agree z s x y) :
      app (app Y (layer dec z s)) x ≤ app (app Y (layer dec z s)) y := by
    rw [← box_at]
    apply app_Y_le
    intro n
    rw [box_at,b.finite]
    exact app_mono (iter_le ..) le_rfl
  exact le_antisymm (side f g a) (side g f fun i => (a i).symm)

end Loop

end Hstar.Observation.Completion.Reflection
