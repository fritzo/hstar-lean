module

public import Hstar.Oracle.RankFoldPresentation
public import Hstar.Oracle.RankFoldClauses
import Hstar.Oracle.RankFoldClauseExact

/-! # Arithmetic by firing clauses over finite programs

The list of fifteen clauses has two unary predicates. The list of
thirteen has one and uses equations to validate the input of a reader.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold.Clauses
open Reflection.Finite (Alphabet Program)
open Reflection.Seeded (normal observe)
open LocalData (tags term target)
open Power (Ctx Env)

variable (a : Alphabet)
local notation "U" => Program (tags a)

def byCount := counted (observe a) (normal a)
def byData := guarded (observe a) (normal a) (reader a)

def model : Predicate → U → Prop
  | .count => Count
  | .proof => Proof a Count

private theorem counted_closed : UnaryHorn.Closed (byCount a) (model a) := by
  intro c mem σ
  rcases List.mem_append.mp mem with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact fun _ => Count.zero
    exact fun i => Count.succ (x := σ 0) i
  exact closed .proof (.count .count) (accept := Count) (holds := model a) rfl
    (fun _ u => u) c h σ

variable {a}

private theorem counting {holds : Predicate → Program (tags a) → Prop}
    (c : UnaryHorn.Closed (byCount a) holds) {x : U} (h : Count x) :
    holds .count x := by
  induction h with
  | zero => exact c _ (.head _) (fun _ => term a .identity) trivial
  | @succ x _ i => exact c _ (.tail _ (.head _)) (fun _ => x) i

theorem counted_iff (k : Predicate) (x : U) :
    UnaryHorn.Least (byCount a) k x ↔ model a k x := by
  refine ⟨fun h => h _ (counted_closed a),fun d holds c => ?_⟩
  cases k with
  | count => exact counting c d
  | proof =>
    exact contains (holds := holds) (k := .proof) (g := .count .count)
       (accept := Count) (fun m i => ⟨m,counting c i,rfl⟩)
      (fun _ h => c _ (List.mem_append_right _ h)) d

theorem guarded_iff (x : U) :
    UnaryHorn.Least (byData a) () x ↔ Proof a (Accept a) x := by
  let g := Reader.data (P := Unit) (observe a) (reader a)
  refine ⟨fun d => d (fun _ => Proof a (Accept a))
    (closed () g rfl (fun x h => ⟨x,h,rfl⟩)),fun d holds c => ?_⟩
  exact contains (g := g) (accept := Accept a) (fun _ h => h) c d

variable {r : Term → Term → Prop}

/-- With two predicates the ground proof keys coincide with the fused keys. -/
theorem counted_fused (h : a.OrbitValid) (p : Seeded.Ground.Presentation (Seeded.Ground.setup a) r)
    (x : Term) :
    let b := Seeded.Ground.setup a
    UnaryHorn.Proof (Audit.Generated r) (byCount b) .proof x ↔ Seeded.Fused.Has b x := by
  let b := Seeded.Ground.setup a
  exact (UnaryHorn.proof_iff (a := tags b) p.convert (byCount b) .proof x).trans
    ((counted_iff .proof (term b x)).trans (RankFold.ground_iff h _))

variable (p : Presentation a r)
include p

/-- With a single predicate the reader is checked by positive equations. -/
theorem ground_iff (x : Term) :
    UnaryHorn.Proof (Audit.Generated r) (byData a) () x ↔ Proves a x :=
  (UnaryHorn.proof_iff (a := tags a) p.convert _ () x).trans (guarded_iff _)

theorem source {Γ : Ctx} (f : Power.Source.Formula Γ) :
    let goal := UnaryHorn.Proof (Audit.Generated r) (byData a) () (target a f.encode)
    (Power.Source.Proof [] f → goal) ∧ (goal → ∀ ρ : Env Γ, f.trueAt ρ) :=
  ⟨fun d => (ground_iff p _).mpr (p.compile f d),fun d => p.correct f ((ground_iff p _).mp d)⟩

end Hstar.Observation.Completion.Reflection.RankFold.Clauses
