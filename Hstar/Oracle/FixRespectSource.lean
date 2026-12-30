module

public import Hstar.Oracle.FixRespect
public import Hstar.Oracle.LoopCollect
import Hstar.Oracle.FixRespectModel
import Hstar.Oracle.FixRespectStream
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.LoopAdequacy
import Hstar.Oracle.LoopGrowth
import Hstar.Oracle.LoopRead
import Hstar.Oracle.SourceTranslation

/-! # Arithmetic from fixed point induction and comprehension
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent
open LocalData (tags tags_valid Syntax term)
open Reflection.Finite (Alphabet Program code)
open Loop (stream atom sorts Reduction Represents)
variable {a : Alphabet} {op : Term} {Γ : Power.Ctx}
local notation "G" => sorts a op
local notation "Q" => Cell (Program (tags a))

/-- The least sequent relation closed under logic, comprehension and
fixed point induction. -/
def Proves (a : Alphabet) (op : Term) (p q : Cell (Program (tags a))) :=
  ∀ r, Logic r → Loop.Collects (stream a) a (atom op) r →
    Rule r (code (tags a) .leastFixedPoint) → r p q

theorem compile (e : Reduction a) {p : Power.Pred Γ} (u : Power.Deriv .full p) :
    Proves a op ((G).env Γ) ((G).lang.translate p) := by
  intro r c k i
  have l : Logic (fun x y : Cell (Syntax a) => r x y) :=
    LocalData.rebase_logic c (term a a.z) (term a a.s) (term a a.fold)
  have w := invariant e.beta c i
  exact Guarded.Iteration.sorted (s := sorts a op) l (e.growth l) (e.reads l)
    (Loop.initial op l e w) (Loop.cover op l k) u

theorem sound (h : a.OrbitValid) (v : Represents a op) {p q : Q} (d : Proves a op p q) :
    Finite.Implies (tags_valid h) p q :=
  d _ (Finite.model _) (Loop.comprehension h v) (valid _)

theorem source (e : Reduction a) (h : a.OrbitValid) (v : Represents a op)
    (p : Power.Source.Formula Γ) :
    let goal := Proves a op ((G).env Γ) ((G).lang.translate p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Power.Env Γ, p.trueAt ρ) :=
  ⟨fun d => compile e d.compile,fun d ρ =>
    (p.meaning ρ).mp (Loop.entails_open h v p.encode ρ (sound h v d))⟩

end Hstar.Observation.Completion.Reflection.FixRespect
