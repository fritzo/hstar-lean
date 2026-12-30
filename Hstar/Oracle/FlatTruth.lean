module

public import Hstar.Oracle.FlatSorts
public import Hstar.Oracle.FlatRelated
import Hstar.Oracle.LoopInvariant
public import Hstar.Oracle.LoopEvaluation
import Hstar.Oracle.LoopAdequacy

/-! # Truth of erased arithmetic formulas

The two translations agree at arbitrary environments. When the membership
action represents all subsets, validity of an erased sequent is equivalent
to truth under every source assignment.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Flat
open Reflection.Finite (Alphabet)
open LocalData (Syntax term evaluate)
open Sequent Shallow
open Power (Ctx Pred Env)
variable {a : Alphabet} (h : a.OrbitValid) (op : Term)
local notation "B" => Sequent.basis (Syntax a)
local notation "G" => sorts a op
local notation "L" => Loop.sorts a op
local notation "HD" => Shallow.Basis.hd (Sequent.basis (Syntax a))
local notation "TL" => Shallow.Basis.tl (Sequent.basis (Syntax a))

theorem related_guard (s : Power.Base) : Related h ((G).guard s) ((L).guard s) := by
  cases s with
  | num => exact Related.eq h (term a (Loop.stream a).observer) (term a (.app .c .identity))
  | sets => exact Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).bot)

theorem related_env : (Γ : Ctx) → Related h ((G).env Γ) ((L).env Γ)
  | [] => Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).bot)
  | s :: Γ => ((related_guard h op s).pull HD).meet ((related_env Γ).pull TL)

theorem related_formula {Γ : Ctx} : (p : Pred Γ) →
    Related h ((G).lang.translate p) ((L).lang.translate p)
  | .eq x y => by
    rw [Language.translate,Language.translate]
    exact Related.eq h (transNum B x) (transNum B y)
  | .mem x (.var i) => by
    rw [Language.translate,Language.translate]
    exact Related.eq h ((B).bin (term a op) (transNum B x) (proj B i)) (proj B i)
  | .mem x (.name p) => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).pull ((B).plug (transNum B x))
  | .bot => by
    rw [Language.translate,Language.translate]
    exact Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).top)
  | .meet p q => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).meet (related_formula q)
  | .imp p q => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).imp (related_formula q)
  | .all s p => by
    rw [Language.translate,Language.translate]
    exact (related_guard h op s).bind (related_formula p)

variable {Γ : Ctx}

theorem seq_iff (p : Pred Γ) :
    Seq (evaluate h (erase ((G).env Γ))) (evaluate h (erase ((G).lang.translate p))) ↔
      LocalData.Entails h ((L).env Γ) ((L).lang.translate p) :=
  (related_env h op Γ).seq_iff (related_formula h op p)

/-- Each guarded environment supplies a source assignment through its
projections. The environment itself need not be a pair. -/
theorem assignment {e : Completion} (d : Holds (evaluate h (erase ((G).env Γ))) e) :
    ∃ ρ : Env Γ, Loop.Assigns a op e ρ := by
  let b := Enumerated.language (DataTerms.value a.z) (DataTerms.value a.s)
    (Splits.fold (DataTerms.value a.k))
  have l : Logic (LocalData.Entails h) := LocalData.rebase_logic
    (Finite.model (LocalData.tags_valid h)) (term a a.z) (term a a.s) (term a a.fold)
  have m (i : Power.Var Γ .num) :
      ∃ n, app (proj b i) e = Generation.run (DataTerms.value a.z) (DataTerms.value a.s) n := by
    have t := (L).lookup l.toCore i e (((related_env h op Γ).holds e).mp d)
    have u := (Finite.pull_at (LocalData.tags_valid h) ((Loop.stream a).guard a) (proj B i) e).mp t
    obtain ⟨n,r⟩ := (Loop.guard_at h _).mp u
    exact ⟨n,(congrArg (fun f => app f e) (LocalData.evaluateProj h i)).symm.trans r.symm⟩
  choose n j using m
  let ρ : Env Γ := fun {s} => match s with
    | .num => n
    | .sets => fun i => Loop.extent a op (app (proj b i) e)
  exact ⟨ρ,j,fun _ => rfl⟩

variable {op} (v : Loop.Represents a op)
include v

theorem exact_output (p : Pred Γ) {e : Completion} {ρ : Env Γ} (i : Loop.Assigns a op e ρ) :
    Decodes (app (evaluate h (erase ((G).lang.translate p))) e) (Power.eval ρ p) := by
  rw [← propext (Loop.exact_output h v p i)]
  exact related_formula h op p e

theorem entails_open (p : Pred Γ) (ρ : Env Γ)
    (d : Seq (evaluate h (erase ((G).env Γ))) (evaluate h (erase ((G).lang.translate p)))) :
    Power.eval ρ p :=
  Loop.entails_open h v p ρ ((seq_iff h op p).mp d)

theorem entails_iff (p : Pred Γ) :
    Seq (evaluate h (erase ((G).env Γ))) (evaluate h (erase ((G).lang.translate p))) ↔
      ∀ ρ : Env Γ, Power.eval ρ p := by
  refine ⟨fun u ρ => entails_open h v p ρ u,fun t =>
    ⟨(related_env h op Γ).form,(related_formula h op p).form,?_⟩⟩
  intro e d
  obtain ⟨ρ,i⟩ := assignment h op d
  exact (exact_output h v p i).holds.mpr (t ρ)

/-- A semantic equivalence. It makes no completeness claim for finite proofs. -/
theorem source_iff (p : Power.Source.Formula Γ) :
    Seq (evaluate h (erase ((G).env Γ))) (evaluate h (erase ((G).lang.translate p.encode))) ↔
      ∀ ρ : Env Γ, p.trueAt ρ :=
  (entails_iff h v p.encode).trans (forall_congr' fun ρ => p.meaning ρ)

theorem source_truth (p : Power.Source.Formula Γ)
    (d : Seq (evaluate h (erase ((G).env Γ)))
      (evaluate h (erase ((G).lang.translate p.encode)))) :
    ∀ ρ : Env Γ, p.trueAt ρ :=
  (source_iff h v p).mp d

end Hstar.Observation.Completion.Reflection.Flat
