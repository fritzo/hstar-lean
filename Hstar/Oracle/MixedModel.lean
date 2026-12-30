module

public import Hstar.Oracle.MixedRules
public import Hstar.Oracle.LoopDirectBounds

/-! # Interpreting feedback rules in the completion
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Mixed
open DataTerms (value value_app)
open UnaryHorn

def TrueIn (h : Completion → Prop) : Fact → Prop
  | .eq x y => value x = value y
  | .holds x => h (value x)

def Sound (h : Completion → Prop) (c : Rule) :=
  ∀ σ : ℕ → Term, (∀ p ∈ c.inputs, TrueIn h (instanceAt σ p)) → TrueIn h (instanceAt σ c.output)

def Models (h : Completion → Prop) (r : List Rule) := ∀ c ∈ r, Sound h c

variable {r : List Rule} {h : Completion → Prop} {p : Fact}

theorem Derives.sound (v : Models h r) (d : Derives r p) : TrueIn h p := by
  induction d with
  | refl => rfl
  | symm _ i => exact Eq.symm i
  | trans _ _ i j => exact Eq.trans i j
  | ap _ _ i j =>
    rw [TrueIn,value_app,value_app]
    exact congrArg₂ app i j
  | convert _ _ i j => exact Eq.mp (congrArg h j) i
  | fire m σ _ i => exact v _ m σ i

theorem Models.cons {c : Rule} (m : Models h r) (v : Sound h c) : Models h (c :: r) := by
  intro k i
  rcases List.mem_cons.mp i with e|e
  · exact e.symm ▸ v
  exact m _ e

open Reflection.Finite (Alphabet Program code)
variable {a : Alphabet} {l : Library Unit}

private theorem read_at (a : Alphabet) (σ : ℕ → Term) (x : Expr ℕ) :
    read (code a ∘ σ) x = code a (Expr.eval σ x) := by
  induction x with
  | var | const => rfl
  | app f t i j =>
    rw [UnaryHorn.read,i,j]
    rfl

theorem model_lift (ev : Program a → Completion) (e : ∀ t, ev (code a t) = value t)
    (v : ∀ x y, Congruence l.equalities x y → code a x = code a y)
    (noTest : ∀ b ∈ l.clauses, b.equations = 0)
    (c : Closed l.clauses (fun _ x => h (ev x))) : Models h (lift l) := by
  intro k m σ hs
  rcases List.mem_append.mp m with i|i
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
    have u := congrArg ev (v _ _ (.law j σ))
    rw [e,e] at u
    exact u
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp i
  have u := c b j (code a ∘ σ)
  unfold Clause.Step at u
  simp only [read_at,e] at u
  apply u
  apply List.forall_iff_forall_mem.mpr
  rintro (⟨k,x⟩|⟨x,y⟩) i
  · simp only [Premise.Holds,read_at,e]
    exact hs (.fact k x) i
  have z := noTest b j
  unfold Clause.equations at z
  exact (List.countP_eq_zero.mp z _ i rfl).elim

end Mixed

end Hstar.Observation.Completion.Reflection
