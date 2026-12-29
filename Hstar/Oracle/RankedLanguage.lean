module

public import Hstar.Oracle.QueryTranslation
public import Hstar.Oracle.ReflectionArithmetic
public import Hstar.Oracle.QueryAction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Interpreting the proof compiler at ranked programs

The concrete target index is the original program and rank. The proof
translation does not require a semantic assumption on the three programs.
The case equations enter when proving soundness.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Ctx Pred)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable (z s k : Completion)
local notation "L" => Enumerated.language z s (Splits.fold k)

def ranked : Language L Query where
  eq := Query.eq
  imp := Query.imp
  meet := Query.meet
  bind
    | .num, q => q.over (orbit z s)
    | .sets, q => q.all
  pull := Query.pull
  action := Query.pull_pull
  eq_pull := Query.eq_pull
  imp_pull := Query.imp_pull
  meet_pull := Query.meet_pull
  bind_pull
    | .num, p, t => p.over_pull _ t
    | .sets, p, t => p.all_pull t

theorem iterations : Iterates L (Splits.fold k) := by
  refine ⟨rfl, rfl, fun x y => ?_⟩
  change app (app S (comp K x)) y = x
  apply ext_app
  intro a
  rw [subs_apply, comp_apply, k_apply]

theorem const_bot : app K BOT = BOT := by
  apply ext_app
  intro a
  rw [k_apply, bot_apply]

theorem const_top : app K TOP = TOP := by
  apply ext_app
  intro a
  rw [k_apply, top_apply]

theorem translate_eq_lower {Γ : Ctx} :
    (p : Pred Γ) → (ranked z s k).translate p = lower z s k p
  | .eq a c => by rw [Language.translate, lower]; rfl
  | .mem a (.var i) => by
    rw [Language.translate, lower]
    change Query.eq _ (app K BOT) = _
    rw [const_bot]
    rfl
  | .mem a (.name p) => by
    rw [Language.translate, lower, translate_eq_lower p]
    rfl
  | .bot => by
    rw [Language.translate, lower]
    change Query.eq (app K BOT) (app K TOP) = _
    rw [const_bot, const_top]
  | .imp p q => by
    rw [Language.translate, lower, translate_eq_lower p, translate_eq_lower q]
    rfl
  | .meet p q => by
    rw [Language.translate, lower, translate_eq_lower p, translate_eq_lower q]
    rfl
  | .all .num p => by rw [Language.translate, lower, translate_eq_lower p]; rfl
  | .all .sets p => by rw [Language.translate, lower, translate_eq_lower p]; rfl

variable {Γ : Ctx} {p : Pred Γ}

def arithmeticProof (d : Power.Deriv .arithmetic p) :
    Proof (ranked z s k) (Splits.fold k) (ByTable (ranked z s k) (Splits.fold k)) Γ
      (lower z s k p) := by
  rw [← translate_eq_lower]
  exact (ranked z s k).arithmetic (iterations z s k) d

def fullProof (d : Power.Deriv .full p) :
    Proof (ranked z s k) (Splits.fold k) Unrestricted Γ (lower z s k p) := by
  rw [← translate_eq_lower]
  exact (ranked z s k).full (iterations z s k) d

end Hstar.Observation.Completion.Reflection
