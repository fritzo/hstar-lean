module

public import Hstar.ShapeWitnesses

/-! Shape-relative runtime tests for any number of holes in arbitrary
programs. No syntactic linearity or normalization premise is needed for
sufficiency or the divergence theorem. -/

@[expose] public section

namespace Hstar.RuntimeShapes

open Observation

abbrev Payloads {count : Nat} (shapes : Fin count → HeadShape) :=
  (k : Fin count) × Fin (shapes k).arity

def program {count : Nat} (c : HeadExpr (Fin count)) (shapes : Fin count → HeadShape) :
    HeadExpr (Payloads shapes) :=
  c.substVars (fun k => (shapes k).bareGeneric.mapVars (fun a => ⟨k, a⟩))

theorem program_joinFree {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) (hc : c.joinFree = true) :
    (program c shapes).joinFree = true := by
  apply c.joinFree_substVars _ hc
  intro k
  rw [HeadExpr.joinFree_mapVars]
  exact (shapes k).bareGeneric_joinFree

theorem program_eval {count : Nat} (c : HeadExpr (Fin count)) (shapes : Fin count → HeadShape)
    (env : Payloads shapes → Behavior) :
    (program c shapes).eval env =
      c.eval (fun k => (shapes k).bareGeneric.eval (fun a => env ⟨k, a⟩)) := by
  simp only [program, HeadExpr.eval_substVars, HeadExpr.eval_mapVars]

theorem program_bottom {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) :
    (program c shapes).eval (fun _ => ⊥) =
      c.eval (fun k => Algebra.denote (shapes k).bottomWitness) := by
  rw [program_eval]
  simp only [HeadShape.bareGeneric_bottom]

theorem program_top {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) :
    (program c shapes).eval (fun _ => ⊤) =
      c.eval (fun k => Algebra.denote (shapes k).topWitness) := by
  rw [program_eval]
  simp only [HeadShape.bareGeneric_top]

/-- A passing generic certificate validates every vector within the shape
envelopes, including joins of witnesses with those shapes. -/
theorem pass_sound {count : Nat} (c : HeadExpr (Fin count)) (shapes : Fin count → HeadShape)
    {n : Nat} {result : HeadResult (Payloads shapes ⊕ Fin n)}
    (h : HeadTest (program c shapes) n result) (hp : result.testPasses = true)
    (w : Fin count → Behavior) (hw : ∀ k, (shapes k).Within (w k)) : c.eval w ≠ ⊥ := by
  have hb := h.pass_sound hp (fun _ => ⊥)
  rw [program_bottom] at hb
  intro he
  exact hb ((c.eval_mono (fun k => (hw k).1)).trans_eq he |>.antisymm _root_.bot_le)

theorem pass_sound_witnesses {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) {n : Nat}
    {result : HeadResult (Payloads shapes ⊕ Fin n)}
    (h : HeadTest (program c shapes) n result) (hp : result.testPasses = true)
    (bodies : (k : Fin count) → Fin (shapes k).arity → Expr (Fin (shapes k).binders)) :
    c.eval (fun k => Algebra.denote ((shapes k).witness (bodies k))) ≠ ⊥ :=
  pass_sound c shapes h hp _ (fun k => (shapes k).witness_within (bodies k))

theorem pass_sound_hasShape {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) {n : Nat}
    {result : HeadResult (Payloads shapes ⊕ Fin n)}
    (h : HeadTest (program c shapes) n result) (hp : result.testPasses = true)
    (w : Fin count → Behavior) (hw : ∀ k, (shapes k).HasShape (w k)) : c.eval w ≠ ⊥ :=
  pass_sound c shapes h hp w (fun k => (hw k).within)

/-- Exact counterexample vector: every payload is BOT and every witness
still has the prescribed binders, selected binder, and head arity. -/
theorem fail_counterexample {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) {n : Nat} {payload : Payloads shapes}
    {args : List (HeadExpr (Payloads shapes ⊕ Fin n))}
    (h : HeadTest (program c shapes) n (.var (.inl payload) args))
    (hj : c.joinFree = true) :
    c.eval (fun k => Algebra.denote (shapes k).bottomWitness) = ⊥ ∧
      ∀ k, (shapes k).HasShape (Algebra.denote (shapes k).bottomWitness) ∧
        (Algebra.denote (shapes k).bottomWitness : Behavior) ≠ ⊥ ∧
        (Code.ofTerm (shapes k).bottomWitness).joinFree = true := by
  constructor
  · have hb := h.fail_bot (program_joinFree c shapes hj)
    rwa [program_bottom] at hb
  · intro k
    exact ⟨(shapes k).bottomWitness_hasShape, (shapes k).witness_ne_bot _,
      (shapes k).bottomWitness_joinFree⟩

/-- Exactness for a terminated generic test: passing is equivalent to
convergence for every vector of closed witnesses with these shapes. -/
theorem pass_iff_all_shapes {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) (hc : c.joinFree = true) {n : Nat}
    {result : HeadResult (Payloads shapes ⊕ Fin n)}
    (h : HeadTest (program c shapes) n result) :
    result.testPasses = true ↔
      ∀ w : Fin count → Behavior, (∀ k, (shapes k).HasShape (w k)) → c.eval w ≠ ⊥ := by
  constructor
  · intro hp w hw
    exact pass_sound_hasShape c shapes h hp w hw
  · intro hr
    cases result with
    | top => rfl
    | var a args =>
      cases a with
      | inr probe => rfl
      | inl payload =>
        have hf := fail_counterexample c shapes h hc
        exact False.elim (hr _ (fun k => (hf.2 k).1) hf.1)

/-- The all-bottom shape vector is the least member of the tested classes. -/
theorem all_shapes_iff_bottom {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) :
    (∀ w : Fin count → Behavior, (∀ k, (shapes k).HasShape (w k)) → c.eval w ≠ ⊥) ↔
      c.eval (fun k => Algebra.denote (shapes k).bottomWitness) ≠ ⊥ := by
  constructor
  · intro h
    exact h _ (fun k => (shapes k).bottomWitness_hasShape)
  · intro h w hw he
    exact h ((c.eval_mono (fun k => (hw k).within.1)).trans_eq he |>.antisymm _root_.bot_le)

/-- Genuine absence of a symbolic head, not exhausted runtime fuel. -/
theorem no_head_diverges {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) (hn : ¬ (program c shapes).HasHead)
    (w : Fin count → Behavior) (hw : ∀ k, (shapes k).Within (w k)) : c.eval w = ⊥ := by
  have ht := (program c shapes).no_head_diverges hn (fun _ => ⊤)
  rw [program_top] at ht
  exact ((c.eval_mono (fun k => (hw k).2)).trans_eq ht).antisymm _root_.bot_le

/-- Strictness relative to the conditioned shapes of the other inputs.
The tested hole itself is BOT, and hence outside its converging shape class. -/
def StrictWithin {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) (hole : Fin count) : Prop :=
  ∀ w : Fin count → Behavior, (∀ j, j ≠ hole → (shapes j).Within (w j)) →
    w hole = ⊥ → c.eval w = ⊥

def upperKilled {count : Nat} (shapes : Fin count → HeadShape) (hole : Fin count) :
    Fin count → Behavior :=
  fun j => if j = hole then ⊥ else Algebra.denote (shapes j).topWitness

/-- The replacement for uniform multi-hole strictness is an exact test at
the upper envelope of the other conditioned shape classes. -/
theorem strictWithin_iff_upperKilled {count : Nat} (c : HeadExpr (Fin count))
    (shapes : Fin count → HeadShape) (hole : Fin count) :
    StrictWithin c shapes hole ↔ c.eval (upperKilled shapes hole) = ⊥ := by
  constructor
  · intro h
    apply h (upperKilled shapes hole)
    · intro j hj
      simp only [upperKilled, hj, ite_false]
      exact (shapes j).witness_within _
    · simp only [upperKilled, ite_true]
  · intro h w hw hb
    have hle : ∀ j, w j ≤ upperKilled shapes hole j := by
      intro j
      by_cases hj : j = hole
      · subst j
        simp only [upperKilled, ite_true, hb]
        exact le_rfl
      · simpa only [upperKilled, hj, ite_false] using (hw j hj).2
    exact ((c.eval_mono hle).trans_eq h).antisymm _root_.bot_le

end Hstar.RuntimeShapes
