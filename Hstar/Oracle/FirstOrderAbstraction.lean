module

public import Hstar.Oracle.ProgramInterpretation
import Hstar.Oracle.CompletedLimits

/-! # Ground equations can constrain arbitrary arguments

Closing an equation with projections gives one ordinary program
equality. In every interpretation the environment can be filled with
an arbitrary tuple, so the original open equation follows.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (first second)
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle}

def slots : (n : ℕ) → Fin n → Term
  | 0 => Fin.elim0
  | 1 => fun _ => .identity
  | n + 2 => fresh (slots (n + 1))

structure Equation where
  arity : ℕ
  left : Exp arity
  right : Exp arity

def Equation.Valid (i : Equation) (o : Ops A) :=
  ∀ v, i.left.run o v = i.right.run o v

def Equation.fact (i : Equation) :=
  assume (.eq (i.left.run syntaxOps (slots i.arity)) (i.right.run syntaxOps (slots i.arity)))

def close (t : List Equation) : Bundle := t.map Equation.fact

theorem close_ok (t : List Equation) (h : ∀ i ∈ t, i.Valid concrete) : Certified (close t) := by
  intro f m σ _
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp m
  change DataTerms.value (i.left.run syntaxOps _) = DataTerms.value (i.right.run syntaxOps _)
  apply ext_app
  intro e
  rw [Exp.evaluate_at,Exp.evaluate_at]
  exact h i j _

namespace Interprets
variable (h : Interprets o s)
include h

theorem fill (v : Fin n → A) : ∃ z, ∀ i, o.post (slots n i) z = v i := by
  induction n with
  | zero => exact ⟨o.const .k,fun i => i.elim0⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨v 0,fun i => ?_⟩
      obtain rfl := Fin.eq_zero i
      exact h.identity _
    | succ n =>
      obtain ⟨y,t⟩ := ih fun i => v i.succ
      obtain ⟨z,j,k⟩ := h.pair (v 0) y
      refine ⟨z,fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact j
      | succ i =>
        change o.post ((slots (n + 1) i).comp second) z = v i.succ
        rw [h.dot,k,t]

theorem run (x : Exp n) (z : A) (v : Fin n → A) (f : ∀ i, o.post (slots n i) z = v i) :
    o.post (x.run syntaxOps (slots n)) z = x.run o v := by
  induction x with
  | var i => exact f i
  | lit t => exact h.const t z
  | post t x ih => exact (h.dot ..).trans (congrArg _ ih)
  | ap _ _ ih jh => exact (h.sub ..).trans (congrArg₂ _ ih jh)

theorem open_eq {i : Equation} (k : i.fact ∈ s) : i.Valid o := by
  have d : Proves s (.eq (i.left.run syntaxOps (slots i.arity))
      (i.right.run syntaxOps (slots i.arity))) :=
    .fire k (fun _ => .k) (fun _ u => nomatch u)
  intro v
  obtain ⟨z,f⟩ := h.fill v
  rw [← h.run i.left z v f,← h.run i.right z v f,h.post,h.post,h.eq d]

theorem equations {t : List Equation} (k : close t ⊆ s) :
    ∀ i ∈ t, Equation.Valid i o :=
  fun _ j => h.open_eq (k (List.mem_map_of_mem j))

end Interprets
end Hstar.Observation.Completion.Reflection.FirstOrder
