module

public import Hstar.SearchAdditivity

/-!
# Pruning scoped join occurrences, including occurrences under binders

`Occurrence n m` describes a path from a root with `n` free variables to
one occurrence in scope `m`. Filling uses that local scope: payloads may
refer to every variable bound above the occurrence. `AdditiveAt` records
the semantic premises at the argument positions on the path. `pathTest`
is the environment-independent syntactic sufficient test.

`bind` describes a path through the body of an applied lambda. Its local
environment uses the actual argument, while an unapplied `lam` must work
at every argument. `observe` instead uses a certified continuation domain;
`ObservesOn` records both join preservation and dependence only on that
domain. Finite pruning requires a nonempty family: preservation
of binary joins alone does not imply preservation of the empty join.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- Join preservation and dependence only on continuation values in `X`. -/
def ObservesOn (X : Set Behavior) (f : Behavior) : Prop :=
  PreservesJoin f ∧ ∀ g h, (∀ x ∈ X, app g x = app h x) → app f g = app f h

end Hstar.Observation.Behavior

namespace Hstar.LambdaKappa

open Observation (Behavior)
open Observation.Behavior

inductive Occurrence : Nat → Nat → Type where
  | hole {n : Nat} : Occurrence n n
  | appLeft {n m : Nat} : Occurrence n m → LambdaKappa n → Occurrence n m
  | appRight {n m : Nat} : LambdaKappa n → Occurrence n m → Occurrence n m
  | joinLeft {n m : Nat} : Occurrence n m → LambdaKappa n → Occurrence n m
  | joinRight {n m : Nat} : LambdaKappa n → Occurrence n m → Occurrence n m
  | lam {n m : Nat} : Occurrence (n + 1) m → Occurrence n m
  | kon {n m : Nat} : Occurrence n m → Occurrence n m
  | bind {n m : Nat} : LambdaKappa n → Occurrence (n + 1) m → Occurrence n m
  | observe {n m : Nat} : LambdaKappa n → Occurrence (n + 1) m → Occurrence n m

namespace Occurrence

def fill {n m : Nat} : Occurrence n m → LambdaKappa m → LambdaKappa n
  | .hole, p => p
  | .appLeft c x, p => .app (c.fill p) x
  | .appRight f c, p => .app f (c.fill p)
  | .joinLeft c x, p => .join (c.fill p) x
  | .joinRight x c, p => .join x (c.fill p)
  | .lam c, p => .lam (c.fill p)
  | .kon c, p => .kon (c.fill p)
  | .bind x c, p => .app (.lam (c.fill p)) x
  | .observe f c, p => .app f (.lam (c.fill p))

def AdditiveAt {n m : Nat} : Occurrence n m → (Fin n → Behavior) → Prop
  | .hole, _ => True
  | .appLeft c _, env => c.AdditiveAt env
  | .appRight f c, env => PreservesJoin (f.denote env) ∧ c.AdditiveAt env
  | .joinLeft c _, env => c.AdditiveAt env
  | .joinRight _ c, env => c.AdditiveAt env
  | .lam c, env => ∀ x, c.AdditiveAt (Fin.cases x env)
  | .kon c, env => c.AdditiveAt env
  | .bind x c, env => c.AdditiveAt (Fin.cases (x.denote env) env)
  | .observe f c, env => ∃ X : Set Behavior,
      ObservesOn X (f.denote env) ∧ ∀ x ∈ X, c.AdditiveAt (Fin.cases x env)

def pathTest {n m : Nat} : Occurrence n m → Bool
  | .hole => true
  | .appLeft c _ | .joinLeft c _ | .joinRight _ c | .kon c => c.pathTest
  | .appRight f c => f.additive && c.pathTest
  | .lam c | .bind _ c => c.pathTest
  | .observe f c => f.additive && c.pathTest

theorem additiveAt_of_pathTest {n m : Nat} (c : Occurrence n m)
    (h : c.pathTest = true) (env : Fin n → Behavior) : c.AdditiveAt env := by
  induction c with
  | hole => trivial
  | appLeft c x ih | joinLeft c x ih | joinRight x c ih | kon c ih => exact ih h env
  | appRight f c ih =>
    obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨f.preservesJoin_of_additive hf env, ih hc env⟩
  | lam c ih => exact fun x => ih h (Fin.cases x env)
  | bind x c ih => exact ih h (Fin.cases (x.denote env) env)
  | observe f c ih =>
    obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨Set.univ, ⟨f.preservesJoin_of_additive hf env, ?_⟩, ?_⟩
    · intro g k hEq
      exact congrArg (Observation.Behavior.app (f.denote env)) (ext (fun x => hEq x trivial))
    · exact fun x _ => ih hc (Fin.cases x env)

theorem prune_join {n m : Nat} (c : Occurrence n m) (env : Fin n → Behavior)
    (h : c.AdditiveAt env) (p q : LambdaKappa m) :
    (c.fill (.join p q)).denote env = (c.fill p).denote env ⊔ (c.fill q).denote env := by
  induction c with
  | hole => exact denote_join env p q
  | appLeft c x ih =>
    change Observation.Behavior.app ((c.fill (.join p q)).denote env) (x.denote env) = _
    rw [ih env h, sup_app]
    rfl
  | appRight f c ih =>
    change Observation.Behavior.app (f.denote env) ((c.fill (.join p q)).denote env) = _
    rw [ih env h.2, h.1]
    rfl
  | joinLeft c x ih =>
    simp only [fill, denote_join, ih env h]
    rw [sup_sup_sup_comm, sup_idem]
  | joinRight x c ih =>
    simp only [fill, denote_join, ih env h]
    rw [sup_sup_sup_comm, sup_idem]
  | lam c ih =>
    apply ext
    intro x
    simp only [fill, denote_lam_apply, sup_app]
    exact ih (Fin.cases x env) (h x) p q
  | kon c ih =>
    apply ext
    intro x
    simp only [fill, denote_kon_apply, sup_app]
    exact ih env h p q
  | bind x c ih =>
    change Observation.Behavior.app ((LambdaKappa.lam (c.fill (.join p q))).denote env)
      (x.denote env) =
      Observation.Behavior.app ((LambdaKappa.lam (c.fill p)).denote env) (x.denote env) ⊔
      Observation.Behavior.app ((LambdaKappa.lam (c.fill q)).denote env) (x.denote env)
    simp only [denote_lam_apply]
    change c.AdditiveAt (Fin.cases (x.denote env) env) at h
    exact ih (Fin.cases (x.denote env) env) h p q
  | observe f c ih =>
    obtain ⟨X, hf, hc⟩ := h
    change Observation.Behavior.app (f.denote env)
      ((LambdaKappa.lam (c.fill (.join p q))).denote env) =
      Observation.Behavior.app (f.denote env) ((LambdaKappa.lam (c.fill p)).denote env) ⊔
      Observation.Behavior.app (f.denote env) ((LambdaKappa.lam (c.fill q)).denote env)
    rw [← hf.1]
    apply hf.2
    intro x hx
    rw [denote_lam_apply, sup_app, denote_lam_apply, denote_lam_apply]
    exact ih (Fin.cases x env) (hc x hx) p q

/-- Nonempty finite pruning, with the first part explicit. All parts use
the same local binder scope and the same surrounding environment. -/
theorem prune_finite {n m : Nat} (c : Occurrence n m) (env : Fin n → Behavior)
    (h : c.AdditiveAt env) (p : LambdaKappa m) (ps : List (LambdaKappa m)) :
    (c.fill (ps.foldl .join p)).denote env =
      ps.foldl (fun acc q => acc ⊔ (c.fill q).denote env) ((c.fill p).denote env) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    change (c.fill (qs.foldl .join (.join p q))).denote env = _
    rw [ih, prune_join c env h]
    rfl

/-- The same pruning equation after compilation of the closed root. -/
theorem compile_prune_join {m : Nat} (c : Occurrence 0 m)
    (h : c.pathTest = true) (p q : LambdaKappa m) :
    (Algebra.denote (c.fill (.join p q)).compile : Behavior) =
      Algebra.denote (c.fill p).compile ⊔ Algebra.denote (c.fill q).compile := by
  simp only [denote_compile]
  exact c.prune_join Fin.elim0 (c.additiveAt_of_pathTest h Fin.elim0) p q

theorem compile_prune_finite {m : Nat} (c : Occurrence 0 m)
    (h : c.pathTest = true) (p : LambdaKappa m) (ps : List (LambdaKappa m)) :
    (Algebra.denote (c.fill (ps.foldl .join p)).compile : Behavior) =
      ps.foldl (fun acc q => acc ⊔ Algebra.denote (c.fill q).compile)
        (Algebra.denote (c.fill p).compile) := by
  simp only [denote_compile]
  exact c.prune_finite Fin.elim0 (c.additiveAt_of_pathTest h Fin.elim0) p ps

/-- Each alternative may mention the selector variable bound above the
join occurrence, exactly as in `λu. (u d | u e)`. -/
theorem choose_pruning (d e : LambdaKappa 1) :
    (Algebra.denote (LambdaKappa.lam (.join (.app (.var 0) d) (.app (.var 0) e))).compile :
      Behavior) =
      Algebra.denote (LambdaKappa.lam (.app (.var 0) d)).compile ⊔
      Algebra.denote (LambdaKappa.lam (.app (.var 0) e)).compile :=
  (Occurrence.lam .hole).compile_prune_join rfl _ _

end Occurrence
end Hstar.LambdaKappa
