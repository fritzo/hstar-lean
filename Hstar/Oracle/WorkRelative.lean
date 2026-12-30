module

public import Hstar.Oracle.WorkAdmit
import Hstar.Oracle.WorkAvailable
import Hstar.Oracle.WorkOrbit

/-! # Relative proof translation for extra axioms of second-order arithmetic

A single sentence contributes one ground fact. The proof translation
does not assume its truth. Soundness of the additional fact in the
completed model is equivalent to its truth in the standard interpretation.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Relative
open Flat UnaryHorn Sequent Shallow
open Power (Ctx Env)
open Power.Source (Formula emptyRen)
open Delta (alphabet code Program Plain)
local notation "L" => Annihilator.zeroSorts alphabet
local notation "R" s => Raw.relation (available s)
variable {s : Bundle} {b : Bool} {Γ : Ctx} (d : core b ⊆ s)
include d

private theorem read (q : Formula Γ) :
    Proves s (target q) ↔ entail (R s) ((L).env Γ) ((L).lang.translate q.encode) := by
  change Proves s (proves (Annihilator.Literal.target alphabet q.encode)) ↔ _
  rw [← available_iff d]
  have e : code (Annihilator.Literal.target alphabet q.encode) = _ :=
    Annihilator.Literal.target_eq alphabet q.encode
  rw [e]
  rfl

theorem detach {p q : Formula Γ} (i : Proves s (target (.imp p q)))
    (j : Proves s (target p)) : Proves s (target q) := by
  rw [read d] at i j ⊢
  rw [Formula.encode,Language.translate] at i
  exact (reads d).logic.useArrow i j

theorem place (p : Formula []) (i : Proves s (target p)) (Γ : Ctx) :
    Proves s (target (p.rename (emptyRen Γ))) := by
  rw [read d] at i ⊢
  have h : MatchesRen (basis Plain) (emptyRen Γ) (basis Plain).i := fun v => nomatch v
  rw [Formula.encode_rename,(L).lang.translate_ren h]
  change entail (R s) ((L).env Γ) (Cell.pull _ _)
  rw [pull_id]
  exact (reads d).logic.trans ((reads d).logic.truth _) i

theorem transfer {ps : List (Formula Γ)} {q : Formula Γ}
    (j : Power.Source.Proof ps q) (k : ∀ p ∈ ps, Proves s (target p)) : Proves s (target q) := by
  induction ps generalizing q with
  | nil => exact embed d ((FoldPair.vanish_arithmetic b q).1 j)
  | cons p ps ih =>
    exact detach d (ih (.impI j) (fun r h => k r (.tail _ h))) (k p (.head _))

/-- Opposing translations of the same sentence identify any two programs. -/
theorem collapse {p : Formula []} (i : Proves s (target p)) (j : Proves s (target (.neg p)))
    (x y : Term) : Proves s (.eq x y) := by
  rw [read d] at i j
  rw [Formula.encode,Power.neg,Language.translate,Language.translate] at j
  have c := (reads d).logic
  have h : entail (R s) (trivialQ Plain) (absurdQ Plain) := c.useArrow j i
  have k := c.trans h (c.explode (Cell.eq (code x : Plain) (code y : Plain)))
  rw [← equality_exchange d,entails d]
  erw [entail,trivialQ,erase_eq (U := Program),erase_eq (U := Program)] at k
  exact k

omit d

def facts (ps : List (Formula [])) : Bundle := ps.map (fun p => assume (target p))

theorem certified_iff (ps : List (Formula [])) :
    Certified (facts ps) ↔ ∀ p ∈ ps, ∀ ρ : Env [], p.trueAt ρ := by
  constructor
  · intro h p m
    apply (Annihilator.Feedback.exactly p).mp
    exact h (assume (target p)) (List.mem_map_of_mem m) (fun _ => .k) trivial
  intro h c i σ _
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp i
  exact (Annihilator.Feedback.exactly p).mpr (h p m)

theorem relative (b : Bool) (ps : List (Formula [])) {q : Formula Γ}
    (j : Power.Source.Proof (ps.map (fun p => p.rename (emptyRen Γ))) q) :
    Proves (core b ++ facts ps) (target q) := by
  have h : core b ⊆ core b ++ facts ps := fun _ m => List.mem_append_left _ m
  apply transfer h j
  intro p m
  obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
  apply place h
  have u : assume (target r) ∈ core b ++ facts ps :=
    List.mem_append_right _ (List.mem_map_of_mem k)
  exact .fire u (fun _ => .k) (fun _ e => nomatch e)

end Hstar.Observation.Completion.Reflection.Work.Relative
