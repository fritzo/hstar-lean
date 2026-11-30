module

public import Hstar.ExtendedPairs
public import Hstar.FirstOrderReconstruction
public import Hstar.Head.Readback
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.AdjointPairs
import Hstar.ExtendedFirstOrder
import Hstar.NormalReadback
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# Finite partial argument maps and their adjunctions

Retained coordinates pass through. Missing coordinates are rounded to TOP
by the retraction and to BOT by the section. These are finite SKJ maps and
form a literal generated adjunction in the extended family.
-/

@[expose] public section

namespace Hstar

theorem reverse_ofFn_eq {α : Type} {n : Nat} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map,
    Function.comp_def]

theorem reverse_ofFn_snoc {α : Type} {n : Nat} (env : Fin n → α) (x : α) :
    (List.ofFn (Fin.snoc env x)).reverse = x :: (List.ofFn env).reverse := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [List.concat_eq_append]
  exact List.reverse_concat

theorem rel_ofFn {α β : Type} (R : α → β → Prop) {n : Nat}
    (f : Fin n → α) (g : Fin n → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

namespace Term

def maskArgument {n : Nat} (keep : Fin n → Bool) (fill : Term) (i : Fin n) :
    Expr (Fin (n + 1)) := if keep i then .var i.castSucc else .const fill

def argumentMask (n : Nat) (keep : Fin n → Bool) (fill : Term) : Term :=
  ((List.ofFn (maskArgument keep fill)).reverse.foldl Expr.app (.var (Fin.last n))).abstractAll

end Term

namespace Observation.Behavior

def maskValues {n : Nat} (keep : Fin n → Bool) (fill : Behavior)
    (env : Fin n → Behavior) (i : Fin n) : Behavior := if keep i then env i else fill

def argumentMask (n : Nat) (keep : Fin n → Bool) (fill : Term) : Behavior :=
  Algebra.denote (Term.argumentMask n keep fill)

theorem maskValues_comp {n : Nat} (keep : Fin n → Bool) (a b : Behavior)
    (env : Fin n → Behavior) :
    maskValues keep a (maskValues keep b env) = maskValues keep a env := by
  funext i
  cases hk : keep i <;> simp only [maskValues, hk, Bool.false_eq_true, ite_false, ite_true]

theorem argumentMask_apply (n : Nat) (keep : Fin n → Bool) (fill : Term)
    (f : Behavior) (env : Fin n → Behavior) :
    applyList (app (argumentMask n keep fill) f) (List.ofFn env).reverse =
      applyList f (List.ofFn (maskValues keep (Algebra.denote fill) env)).reverse := by
  have hh := Expr.abstractAll_apply
    ((List.ofFn (Term.maskArgument keep fill)).reverse.foldl Expr.app (.var (Fin.last n)))
    (Fin.snoc env f)
  rw [reverse_ofFn_snoc, applyList, Expr.eval_foldl_app] at hh
  have he : (List.ofFn (Term.maskArgument keep fill)).reverse.map
      (Algebra.eval (Fin.snoc env f)) =
      (List.ofFn (maskValues keep (Algebra.denote fill) env)).reverse := by
    rw [List.map_reverse, List.map_ofFn]
    congr 2
    funext i
    cases hk : keep i <;>
      simp only [Function.comp_def, Term.maskArgument, maskValues, hk,
        Bool.false_eq_true, ite_false, ite_true, Algebra.eval, Fin.snoc_castSucc]
  rw [he] at hh
  simpa only [argumentMask, Term.argumentMask, Algebra.eval, Fin.snoc_last] using hh

theorem argumentMask_admissible (n : Nat) (keep : Fin n → Bool) :
    Algebra.Admissible (argumentMask n keep .top) (argumentMask n keep .bottom) := by
  apply (Algebra.admissible_iff _ _).mpr
  intro f
  apply le_of_applyList_fin n
  intro env
  change applyList (app (argumentMask n keep .top) (app (argumentMask n keep .bottom) f))
    (List.ofFn env).reverse ≤ applyList f (List.ofFn env).reverse
  rw [argumentMask_apply, argumentMask_apply, denote_top, denote_bottom, maskValues_comp]
  apply applyList_mono₂ le_rfl
  apply List.rel_reverse
  apply rel_ofFn
  intro i
  cases hk : keep i <;>
    simp only [maskValues, hk, Bool.false_eq_true, ite_false, ite_true]
  · exact _root_.bot_le
  · exact le_rfl

theorem argumentMask_galois (n : Nat) (keep : Fin n → Bool) :
    GaloisConnection (app (argumentMask n keep .top)) (app (argumentMask n keep .bottom)) := by
  apply galois_of_admissible_unit (argumentMask_admissible n keep)
  intro f
  apply le_of_applyList_fin n
  intro env
  rw [argumentMask_apply, argumentMask_apply, denote_bottom, denote_top, maskValues_comp]
  apply applyList_mono₂ le_rfl
  apply List.rel_reverse
  apply rel_ofFn
  intro i
  cases hk : keep i <;>
    simp only [maskValues, hk, Bool.false_eq_true, ite_false, ite_true]
  · exact _root_.le_top
  · exact le_rfl

/-- The retraction has a first-order form even with missing coordinates. -/
theorem argumentMask_top_firstOrder (n : Nat) (keep : Fin n → Bool) :
    ∃ ys : List (HeadArgument (Fin n)), ∀ (f : Behavior) (env : Fin n → Behavior),
      applyList (app (argumentMask n keep .top) f) (List.ofFn env) =
        applyList f (ys.map (HeadArgument.value env)) := by
  refine ⟨List.ofFn (fun i => if keep i.rev then HeadArgument.var i else .top), ?_⟩
  intro f env
  have hh := argumentMask_apply n keep .top f (fun i => env i.rev)
  rw [denote_top] at hh
  simp only [reverse_ofFn_eq, Fin.rev_rev, maskValues] at hh
  rw [hh, List.map_ofFn]
  congr 2
  funext i
  cases hk : keep i.rev <;>
    simp only [Function.comp_def, hk, Bool.false_eq_true, ite_false, ite_true, HeadArgument.value]

private theorem right_adjoint_unique {r s t : Behavior}
    (hs : GaloisConnection (app r) (app s)) (ht : GaloisConnection (app r) (app t)) : s = t := by
  apply ext
  intro x
  apply le_antisymm
  · exact (ht (app s x) x).mp ((hs (app s x) x).mpr le_rfl)
  · exact (hs (app t x) x).mp ((ht (app t x) x).mpr le_rfl)

theorem argumentMask_extended (n : Nat) (keep : Fin n → Bool) :
    ExtendedPair (argumentMask n keep .top, argumentMask n keep .bottom) := by
  obtain ⟨ys, hact⟩ := argumentMask_top_firstOrder n keep
  obtain ⟨p, hp, hgal, hr⟩ := firstOrder_adjunction_extended n ys _ hact
  have hgal' : GaloisConnection (app (argumentMask n keep .top)) (app p.2) := by
    rw [← hr]
    exact hgal
  have hs : p.2 = argumentMask n keep .bottom := right_adjoint_unique hgal' (argumentMask_galois n keep)
  have he : p = (argumentMask n keep .top, argumentMask n keep .bottom) := Prod.ext hr hs
  rwa [he] at hp

end Observation.Behavior
end Hstar
