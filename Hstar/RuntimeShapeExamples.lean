module

public import Hstar.GenericHeadEvaluation
public import Hstar.RuntimeShapeSource
public import Hstar.JointStrictness

/-! Checked runtime examples, including the two shape vectors from the
design note, binder-dependent payloads, joins within a shape, and a genuine
divergent program. -/

@[expose] public section

namespace Hstar.RuntimeShapeExamples

open Observation

def boxShape : HeadShape := ⟨1, 0, 1⟩
def secondShape : HeadShape := ⟨2, 1, 0⟩

/-- `λf. v₁ (v₀ f)`. -/
def chain : LambdaKappa 2 := .lam (.app (.var 2) (.app (.var 1) (.var 0)))

def boxes : Fin 2 → HeadShape := fun _ => boxShape
def mixed : Fin 2 → HeadShape := Fin.cases secondShape (Fin.cases boxShape Fin.elim0)

theorem chain_skeleton : chain.skeleton = true ∧ chain.occurrences 0 = 1 ∧
    chain.occurrences 1 = 1 := ⟨by decide, by decide, by decide⟩

set_option maxRecDepth 4000 in
theorem boxes_pass :
    HeadExpr.checkHead 400 1 (RuntimeShapes.program chain.toHeadExpr boxes) = some true := by
  decide

set_option maxRecDepth 4000 in
theorem mixed_fail :
    HeadExpr.checkHead 400 1 (RuntimeShapes.program chain.toHeadExpr mixed) = some false := by
  decide

theorem boxes_sound (w : Fin 2 → Behavior) (hw : ∀ k, (boxes k).Within (w k)) :
    chain.denote w ≠ ⊥ := by
  obtain ⟨result, hr, hp⟩ := HeadExpr.checkHead_certificate 400 1 _ true boxes_pass
  exact chain.shape_test_pass boxes hr hp w hw

theorem mixed_counterexample :
    chain.denote (fun k => Algebra.denote (mixed k).bottomWitness) = ⊥ ∧
      ∀ k, (mixed k).HasShape (Algebra.denote (mixed k).bottomWitness) ∧
        (Algebra.denote (mixed k).bottomWitness : Behavior) ≠ ⊥ := by
  constructor
  · have h := HeadExpr.checkHead_false_bot 400 1 _ mixed_fail
      (RuntimeShapes.program_joinFree _ _ (chain.toHeadExpr_joinFree chain_skeleton.1))
    rwa [RuntimeShapes.program_bottom, chain.eval_toHeadExpr] at h
  · intro k
    exact ⟨(mixed k).bottomWitness_hasShape, (mixed k).witness_ne_bot _⟩

/-- The unknown argument may be the bound input itself, as in `λa. a a`. -/
theorem dependent_payload_exact :
    boxShape.generic.eval (fun _ => Algebra.denote ((Expr.var (0 : Fin 1)).closeFunction)) =
      (Algebra.denote (boxShape.witness (fun _ => .var (0 : Fin 1))) : Behavior) :=
  boxShape.generic_witness (fun _ => .var (0 : Fin 1))

theorem joined_boxes_sound (a b : Fin 2 → Behavior)
    (ha : ∀ k, (boxes k).HasShape (a k)) (hb : ∀ k, (boxes k).HasShape (b k)) :
    chain.denote (fun k => a k ⊔ b k) ≠ ⊥ :=
  boxes_sound _ (fun k => (boxes k).within_sup (ha k).within (hb k).within)

theorem chain_apply (env : Fin 2 → Behavior) (f : Behavior) :
    Behavior.app (chain.denote env) f = Behavior.app (env 1) (Behavior.app (env 0) f) := by
  rw [chain, LambdaKappa.denote_lam_apply]
  rfl

theorem box_upper_apply (x : Behavior) :
    Behavior.app (Algebra.denote boxShape.topWitness) x = Behavior.app x ⊤ := by
  have h := boxShape.witness_apply (fun _ => .const .top) (fun _ : Fin 1 => x)
  simpa only [HeadShape.topWitness, boxShape, List.ofFn_succ, List.ofFn_zero,
    Algebra.eval, Behavior.denote_top, Behavior.applyList] using h

/-- Both holes are strict after conditioning the other hole to box shapes,
despite uniform untyped multi-hole strictness being impossible here. -/
theorem boxes_strictWithin (hole : Fin 2) :
    RuntimeShapes.StrictWithin chain.toHeadExpr boxes hole := by
  apply (RuntimeShapes.strictWithin_iff_upperKilled chain.toHeadExpr boxes hole).mpr
  rw [chain.eval_toHeadExpr]
  apply Behavior.ext
  intro f
  rw [chain_apply, Behavior.bot_apply]
  by_cases hz : hole = 0
  · subst hole
    change Behavior.app (Algebra.denote boxShape.topWitness) (Behavior.app ⊥ f) = ⊥
    rw [Behavior.bot_apply, box_upper_apply, Behavior.bot_apply]
  · have hn : hole.val ≠ 0 := by
      intro h
      exact hz (Fin.ext h)
    have ho : hole = 1 := Fin.ext (by have hb := hole.isLt; omega)
    subst hole
    change Behavior.app ⊥ (Behavior.app (Algebra.denote boxShape.topWitness) f) = ⊥
    rw [Behavior.bot_apply]

/-- The finite divergent self-application term from `Constants.lean`. -/
def omega : HeadExpr (Fin 1) := .const (.ofTerm .bottom)

theorem omega_no_head : ¬ (RuntimeShapes.program omega (fun _ => boxShape)).HasHead := by
  intro h
  have hn := (RuntimeShapes.program omega (fun _ => boxShape)).hasHead_iff_top_ne_bot.mp h
  apply hn
  change Behavior.ofCode (.ofTerm .bottom) = ⊥
  exact (Behavior.denote_eq .bottom).symm.trans Behavior.denote_bottom

theorem omega_all_shapes_diverge (w : Fin 1 → Behavior)
    (hw : ∀ k, boxShape.Within (w k)) : omega.eval w = ⊥ :=
  RuntimeShapes.no_head_diverges omega (fun _ => boxShape) omega_no_head w hw

end Hstar.RuntimeShapeExamples
