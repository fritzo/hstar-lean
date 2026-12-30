module

public import Hstar.Oracle.LocalSpelling

/-! # A finite unary theory with power set as successor
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Shallow Generation DataTerms Reflection.Finite Sequent
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Insertion
open Power (Ctx Pred)

def hierarchy (label : Term) := powerAlphabet (DataTerms.one label) label

variable (label : Term)

theorem admissible : (hierarchy label).OrbitValid :=
  power_admissible (i := ()) (spells_one label) rfl

theorem noGlobal (k : Completion) :
    ¬ Splits (value (hierarchy label).z) (value (hierarchy label).s) k :=
  (strict_extension (i := ()) (spells_one label) rfl).2 k

theorem hierarchy_full {Γ : Ctx} {p : Pred Γ} (u : Power.Deriv .full p) :
    Theorem (hierarchy label) (target (hierarchy label) p) :=
  compile _ u

theorem hierarchy_correct {p : Pred []} (ρ : Power.Env [])
    (u : Theorem (hierarchy label) (target (hierarchy label) p)) : Power.eval ρ p :=
  correct (admissible label) p ρ u

theorem hierarchy_consistent :
    ¬ Theorem (hierarchy label) (target (hierarchy label) (Power.Expr.bot (Γ := []))) :=
  fun b => hierarchy_correct label (fun {_} i => nomatch i) b


end Hstar.Observation.Completion.Reflection.LocalData
