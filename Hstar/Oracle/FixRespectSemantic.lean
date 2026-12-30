module

public import Hstar.Oracle.FixRespectList
public import Hstar.Oracle.LoopImage
public import Hstar.Oracle.LoopSpelling
import Hstar.Oracle.FixRespectUpper
import Hstar.Oracle.LoopAdequacy
import Hstar.Oracle.LoopDirectImage

/-! # Soundness at all assignments for source targets
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Board LocalData RankFold UnaryHorn
open Loop (atom Represents)
open Reflection.Finite (Alphabet Program)
variable {a : Alphabet} {op : Term} (h : a.OrbitValid)

/-- Any proof key decodes after identification by denotation. -/
theorem all_keys (v : Represents a op) {x : Program (tags a)}
    (d : Least (clauses a (atom op)) () x) : Loop.Image.Valid h x :=
  d.map (identify h) _ (closed (semantic_valid h) (semantic_computes h)
    (Loop.Direct.reads_count h) (Loop.comprehension (semantic_valid h) v))

include h in
theorem upper (v : Represents a op) {Γ : Power.Ctx} (p : Power.Source.Formula Γ)
    (d : Least (clauses a (atom op)) () (term a (Loop.target a op p.encode))) :
    ∀ ρ : Power.Env Γ, p.trueAt ρ := by
  rw [Loop.target_key] at d
  have j := all_keys h v d
  intro ρ
  apply (p.meaning ρ).mp
  apply Loop.entails_open h v
  exact (Loop.Image.pair (p := send _) (q := send _) (h := h) rfl rfl).mp j

end Hstar.Observation.Completion.Reflection.FixRespect
