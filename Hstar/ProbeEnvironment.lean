module

public import Hstar.ProbeAlgebra
import Hstar.ProbeGap
public import Hstar.Polynomial.Casts

/-! # Shared evaluation under a joint family of environments -/

@[expose] public section

namespace Hstar.Observation.Positive

open Hstar.Polynomial (substExpr eval_substExpr)

/-- All coordinates are tested by a single open expression. -/
structure Env (α : Type) where
  read : α → Behavior

namespace Env

variable {α β γ : Type}

def eval (e : Expr α) (ρ : Env α) : Behavior := Algebra.eval ρ.read e

instance : TopologicalSpace (Env α) :=
  TopologicalSpace.generateFrom {u | ∃ (e : Expr α) (p : Term), u = eval e ⁻¹' success p}

theorem continuous_expr (e : Expr α) : Continuous (eval e) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨e, p, rfl⟩

def changeVars (σ : α → Expr β) (ρ : Env β) : Env α := ⟨fun i => eval (σ i) ρ⟩

theorem eval_change (σ : α → Expr β) (e : Expr α) :
    eval e ∘ changeVars σ = eval (substExpr σ e) :=
  funext fun ρ => (eval_substExpr σ e ρ.read).symm

theorem continuous_change (σ : α → Expr β) : Continuous (changeVars σ) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨e, p, rfl⟩
  rw [← Set.preimage_comp, eval_change]
  exact (isOpen_success p).preimage (continuous_expr _)

abbrev Joint (α : Type) := {W : Set (Env α) // IsIrreducible W ∧ IsClosed W}

def transport (σ : α → Expr β) (W : Joint β) : Joint α :=
  ⟨closure (changeVars σ '' W.val),
    (W.property.1.image _ (continuous_change σ).continuousOn).closure, isClosed_closure⟩

theorem transport_id (W : Joint α) : transport Expr.var W = W := by
  apply Subtype.ext
  change closure (changeVars Expr.var '' W.val) = W.val
  have h : changeVars (α := α) Expr.var = id := rfl
  rw [h, Set.image_id, W.property.2.closure_eq]

theorem transport_comp (σ : α → Expr β) (τ : β → Expr γ) (W : Joint γ) :
    transport σ (transport τ W) = transport (fun i => substExpr τ (σ i)) W := by
  apply Subtype.ext
  change closure (changeVars σ '' closure (changeVars τ '' W.val)) =
    closure (changeVars _ '' W.val)
  rw [closure_image_closure (continuous_change σ), Set.image_image]
  have he : (fun ρ => changeVars σ (changeVars τ ρ)) =
      changeVars (fun i => substExpr τ (σ i)) := by
    funext ρ
    exact congrArg Env.mk (funext fun i => (eval_substExpr τ (σ i) ρ.read).symm)
  rw [he]

/-- All occurrences, including in both arguments of an application, see the same tuple. -/
def observe (e : Expr α) (W : Joint α) : Point :=
  Point.ofSet (eval e '' W.val) (W.property.1.image _ (continuous_expr e).continuousOn)

theorem observe_subst (σ : α → Expr β) (e : Expr α) (W : Joint β) :
    observe e (transport σ W) = observe (substExpr σ e) W := by
  apply Subtype.ext
  change closure (eval e '' closure (changeVars σ '' W.val)) =
    closure (eval (substExpr σ e) '' W.val)
  rw [closure_image_closure (continuous_expr e), Set.image_image, ← eval_change]
  rfl

theorem observe_congr {e d : Expr α} (W : Joint α) (h : ∀ ρ ∈ W.val, eval e ρ = eval d ρ) :
    observe e W = observe d W :=
  Subtype.ext (congrArg closure (Set.image_congr h))

theorem shared_le_independent (e d : Expr α) (W : Joint α) :
    observe (.app e d) W ≤ Point.ap (observe e W) (observe d W) := by
  refine closure_minimal ?_ (Point.ap _ _).property.2
  rintro _ ⟨ρ, hρ, rfl⟩
  exact Point.ap_mem (F := observe e W) (X := observe d W)
    (f := eval e ρ) (x := eval d ρ) (subset_closure ⟨ρ, hρ, rfl⟩)
      (subset_closure ⟨ρ, hρ, rfl⟩)

/-- A coordinate transformation can repeat one variable among fixed constants. -/
theorem continuous_assign (σ : α → Option β) (v : β → Behavior) :
    Continuous fun x : Behavior => (⟨fun i => Algebra.extend v x (σ i)⟩ : Env α) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨e, p, rfl⟩
  have he : eval e ∘ (fun x => (⟨fun i => Algebra.extend v x (σ i)⟩ : Env α)) =
      Behavior.app (Algebra.eval v (e.rename σ).abstract) := by
    funext x
    exact ((Algebra.abstract_apply (e.rename σ) v x).trans
      (Algebra.eval_rename e σ (Algebra.extend v x))).symm
  rw [← Set.preimage_comp, he]
  exact (isOpen_success p).preimage (continuous_apply _)

def two (x y : Behavior) : Env Bool := ⟨fun i => if i then y else x⟩

private theorem continuous_two_left (y : Behavior) : Continuous fun x => two x y := by
  have he : (fun x => two x y) = (fun x =>
      (⟨fun i : Bool => Algebra.extend (fun _ : Unit => y) x (if i then some () else none)⟩ :
        Env Bool)) := by
    funext x
    exact congrArg Env.mk (funext fun i => by cases i <;> rfl)
  rw [he]
  exact continuous_assign (fun i : Bool => if i then some () else none) _

private theorem continuous_two_right (x : Behavior) : Continuous (two x) := by
  have he : two x = (fun y =>
      (⟨fun i : Bool => Algebra.extend (fun _ : Unit => x) y (if i then none else some ())⟩ :
        Env Bool)) := by
    funext y
    exact congrArg Env.mk (funext fun i => by cases i <;> rfl)
  rw [he]
  exact continuous_assign (fun i : Bool => if i then none else some ()) _

def diagonal (x : Behavior) : Env Bool := ⟨fun _ => x⟩

theorem continuous_diagonal : Continuous diagonal :=
  continuous_assign (fun _ : Bool => (none : Option Unit)) (fun _ => ⊥)

def jointOf (W : Set (Env α)) (h : IsIrreducible W) : Joint α :=
  ⟨closure W, h.closure, isClosed_closure⟩

theorem observe_jointOf (e : Expr α) (W : Set (Env α)) (h : IsIrreducible W) :
    (observe e (jointOf W h)).val = closure (eval e '' W) :=
  closure_image_closure (continuous_expr e)

def combine : Expr Bool := .app (.app (.const .j) (.var false)) (.var true)

theorem combine_two (x y : Behavior) : eval combine (two x y) = x ⊔ y :=
  Behavior.j_apply x y

/-- Equal marginals can hide a strict increase visible to one joint program. -/
theorem same_marginals :
    ∃ U V : Joint Bool, (∀ i, observe (.var i) U = observe (.var i) V) ∧
      observe combine U < observe combine V := by
  let X := pack '' Set.univ
  have hi : IsIrreducible X := Behavior.ObservedPair.irreducible.image pack
    continuous_pack.continuousOn
  have hd := hi.image diagonal continuous_diagonal.continuousOn
  have hp := irreducible_image₂ hi hi continuous_two_left continuous_two_right
  refine ⟨jointOf _ hd, jointOf _ hp, fun i => ?_, ?_⟩
  · apply Subtype.ext
    rw [observe_jointOf, observe_jointOf]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨two y y, ⟨y, hy, y, hy, rfl⟩, by cases i <;> rfl⟩
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      cases i
      · exact ⟨diagonal y, ⟨y, hy, rfl⟩, rfl⟩
      · exact ⟨diagonal z, ⟨z, hz, rfl⟩, rfl⟩
  · have he : eval combine '' (diagonal '' X) = X := by
      rw [Set.image_image]
      have h (x : Behavior) : eval combine (diagonal x) = x :=
        (Behavior.j_apply x x).trans (sup_idem x)
      simp only [h, Set.image_id']
    change (observe _ _).val ⊂ (observe _ _).val
    rw [observe_jointOf, observe_jointOf, he]
    refine ⟨closure_mono ?_, fun h => ?_⟩
    · intro x hx
      exact ⟨two x x, ⟨x, hx, x, hx, rfl⟩, (combine_two x x).trans (sup_idem x)⟩
    · obtain ⟨p, a, b, hs, hn⟩ := mixed_pair_success
      have hz : pack a ⊔ pack b ∈ closure X := h (subset_closure
        ⟨two (pack a) (pack b), ⟨_, ⟨a, Set.mem_univ _, rfl⟩, _, ⟨b, Set.mem_univ _, rfl⟩, rfl⟩,
          combine_two _ _⟩)
      obtain ⟨_, ha, z, _, rfl⟩ := (mem_closure_iff.mp hz) _ (isOpen_success p) hs
      exact hn z ha

theorem observe_const_app (c : Term) (e : Expr α) (W : Joint α) :
    observe (.app (.const c) e) W =
      Point.push _ (continuous_apply (Algebra.denote c)) (observe e W) := by
  apply Subtype.ext
  change closure (eval _ '' W.val) =
    closure (Behavior.app (Algebra.denote c) '' closure (eval e '' W.val))
  rw [closure_image_closure (continuous_apply _), Set.image_image]
  rfl

/-- Even the two operand families of a single application do not determine its result. -/
theorem shared_lt_independent :
    ∃ (W : Joint Bool) (e d : Expr Bool),
      observe (.app e d) W < Point.ap (observe e W) (observe d W) := by
  obtain ⟨U, V, hm, hs⟩ := same_marginals
  let e : Expr Bool := .app (.const .j) (.var false)
  have he : observe e U = observe e V := by
    unfold e
    rw [observe_const_app, observe_const_app, hm]
  refine ⟨U, e, .var true, hs.trans_le ?_⟩
  rw [he, hm]
  exact shared_le_independent e (.var true) V

end Env
end Hstar.Observation.Positive
