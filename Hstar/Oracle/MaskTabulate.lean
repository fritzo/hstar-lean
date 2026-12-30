module

public import Hstar.Oracle.MaskProduct
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.Callback

/-! # Finite iteration of placement at every depth
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace MaskStream
open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def advance := (Term.b ▹ putR) ◆ shift readR
def tabulate (f : Term) := Term.closure ▹ advance ▹ (putL ◆ f ◆ readL)

theorem putR_sup {ι : Type} (g : ι → Completion) :
    app (value putR) (⨆ n, g n) = ⨆ n, app (value putR) (g n) := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  apply ext_app
  intro y
  simp only [putR_at,iSup_app_left]

theorem putR_bot : app (value putR) BOT = BOT := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  apply ext_app
  intro y
  simp only [putR_at,bot_apply]

theorem advance_at (t p : Completion) :
    app (app (value advance) t) p = app (value putR) (app t (app (value readR) p)) := by
  simp only [advance,value_comp,comp_apply,value_app,shift]
  change app (comp (value putR) (app (Orbit.shift (value readR)) t)) p = _
  rw [comp_apply,Orbit.shift_at]

theorem advance_sup {ι : Type} (f : ι → Completion) :
    app (value advance) (⨆ i, f i) = ⨆ i, app (value advance) (f i) := by
  apply ext_app
  intro p
  simp only [advance_at,iSup_app_left,putR_sup]

local notation "V" => embed (Algebra.denote Term.closure)

theorem closure_sup (t f : Completion)
    (e : ∀ g : ℕ → Completion, app t (⨆ i, g i) = ⨆ i, app t (g i)) :
    app (app V t) f = ⨆ n : ℕ, (app t)^[n] f := by
  apply le_antisymm
  · apply closure_le (le_iSup (fun n : ℕ => (app t)^[n] f) 0)
    rw [e]
    apply iSup_le
    intro n
    exact le_iSup_of_le (n+1) (Function.iterate_succ_apply' (app t) n f).ge
  apply iSup_le
  intro n
  induction n with
  | zero => exact le_closure _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (app_mono le_rfl ih).trans (map_closure_le _ _)

theorem stage (f : Term) (n : ℕ) (p : Completion) :
    app ((app (value advance))^[n] (value (putL ◆ f ◆ readL))) p =
      place n (app (value f) (view n p)) := by
  induction n generalizing p with
  | zero => simp only [Function.iterate_zero_apply,value_comp,comp_apply,place,view]
  | succ n ih =>
    rw [Function.iterate_succ_apply',advance_at,ih,place_succ,view_succ]

theorem tabulate_at (f : Term) (p : Completion) :
    app (value (tabulate f)) p = pack (fun n => app (value f) (view n p)) := by
  rw [tabulate,value_app,value_app,show value .closure = V from rfl,
    closure_sup _ _ advance_sup,iSup_app_left,pack]
  exact iSup_congr fun n => stage ..

theorem repack (p : Completion) :
    app (value (tabulate .identity)) p = pack (fun n => view n p) := by
  simp only [tabulate_at,show value .identity = I from rfl,identity_apply]

theorem repack_fixed {s : ℕ → Completion} (d : ∀ n, s n ≤ I) :
    app (value (tabulate .identity)) (pack s) = pack s := by
  rw [repack]
  simp only [view_pack d]

def allTerm := Term.closure ▹ putR ▹ (putL ▹ Term.identity)

theorem allTerm_at : value allTerm = pack (fun _ => I) := by
  rw [allTerm,value_app,value_app,value_app,show value .closure = V from rfl,
    closure_sup _ _ putR_sup]
  rfl

theorem induction {p : Completion} (z : app (value putL) I ≤ p) (s : app (value putR) p ≤ p) :
    pack (fun _ => I) ≤ p := by
  rw [← allTerm_at,allTerm,value_app,value_app,value_app]
  exact closure_le z s

end MaskStream

end Hstar.Observation.Completion
