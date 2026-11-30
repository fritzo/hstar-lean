module

public import Hstar.Head.Check
public import Hstar.CandidatePairs
public import Hstar.FixedPointApproximation
import Mathlib.Order.BoundedOrder.Lattice

/-!
# A finite recursive enumeration of pairs

Church-encoded pairs are combined by precomposition, postcomposition, and
composition of section/retraction pairs. Finite unfoldings enumerate finite
lists exactly; the operational approximation theorem supplies their supremum.
No completeness claim about all admissible pairs is made here.
-/

@[expose] public section

namespace Hstar

local notation "v0" => Expr.var none
local notation "v1" => Expr.var (some none)
local notation "v2" => Expr.var (some (some none))
local notation "v3" => Expr.var (some (some (some none)))

namespace Term

def postPair : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.const .pair) (.app (.const .b) v1)) (.app (.const .b) v0))))

def prePair : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.const .pair) (.app (.const .cb) v0)) (.app (.const .cb) v1))))

def composePair : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app (.const .pair) (.app (.app (.const .b) v3) v1))
    (.app (.app (.const .b) v0) v2))))))

def composeFrom : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app v2 (.app (.app (.const .composePair) v1) v0)))))

def combinePairs : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app v1 (.app (.const .composeFrom) v0))))

def pairList : List (Term × Term) → Term
  | [] => .bottom
  | (r, t) :: rest => .join (.app (.app .pair r) t) (pairList rest)

/-- The corrected Z3 bases, together with the dissertation's arity bases. -/
def pairSeeds : List (Term × Term) :=
  [(.identity, .identity), (.bottom, .top), (.div, .bottom),
    (.w, .joinArgs), (.c, .c), (.lower, .k), (.push, .pull)]

def pairStep : Term := Expr.close (Expr.abstract
  (.app (.app (.const .j) v0)
    (.app (.app (.const .j) (.const (pairList pairSeeds)))
      (.app (.app (.const .j) (.app v0 (.const .postPair)))
        (.app (.app (.const .j) (.app v0 (.const .prePair)))
          (.app (.app (.const .combinePairs) v0) v0))))))

def generatedPairs : Term := .app .leastFixedPoint .pairStep

end Term

namespace Observation.Behavior

open scoped Algebra

abbrev PairData := Behavior × Behavior

def postPair (p : PairData) : PairData :=
  (app (Algebra.denote .b) p.1, app (Algebra.denote .b) p.2)

def prePair (p : PairData) : PairData :=
  (app (Algebra.denote .cb) p.2, app (Algebra.denote .cb) p.1)

def composePair (p q : PairData) : PairData :=
  (Algebra.comp p.1 q.1, Algebra.comp q.2 p.2)

def pairFold : List PairData → Behavior
  | [] => ⊥
  | p :: rest => Algebra.pair p.1 p.2 ⊔ pairFold rest

def pairSeeds : List PairData := Term.pairSeeds.map (fun p => (Algebra.denote p.1, Algebra.denote p.2))

def pairStep (a : Behavior) : Behavior :=
  a ⊔ (pairFold pairSeeds ⊔ (app a (Algebra.denote .postPair) ⊔
    (app a (Algebra.denote .prePair) ⊔ app (app (Algebra.denote .combinePairs) a) a)))

def nextPairs (ps : List PairData) : List PairData :=
  ps ++ (pairSeeds ++ (ps.map postPair ++ (ps.map prePair ++
    ps.flatMap (fun p => ps.map (composePair p)))))

def pairApproximants : Nat → List PairData
  | 0 => []
  | n + 1 => nextPairs (pairApproximants n)

def generatedPairs : Behavior := fixed (Algebra.denote .pairStep)

theorem pair_apply (r t f : Behavior) : app (Algebra.pair r t) f = app (app f r) t :=
  Algebra.pair_apply _ _ _

theorem postPair_apply (r t : Behavior) :
    app (app (Algebra.denote .postPair) r) t =
      Algebra.pair (postPair (r, t)).1 (postPair (r, t)).2 := by
  change (Algebra.denote .postPair : Behavior) ⬝ r ⬝ t = _
  simp only [Term.postPair, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem prePair_apply (r t : Behavior) :
    app (app (Algebra.denote .prePair) r) t =
      Algebra.pair (prePair (r, t)).1 (prePair (r, t)).2 := by
  change (Algebra.denote .prePair : Behavior) ⬝ r ⬝ t = _
  simp only [Term.prePair, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem composePair_apply (r t r' t' : Behavior) :
    app (app (app (app (Algebra.denote .composePair) r) t) r') t' =
      Algebra.pair (composePair (r, t) (r', t')).1 (composePair (r, t) (r', t')).2 := by
  change (Algebra.denote .composePair : Behavior) ⬝ r ⬝ t ⬝ r' ⬝ t' = _
  simp only [Term.composePair, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem composeFrom_apply (a r t : Behavior) :
    app (app (app (Algebra.denote .composeFrom) a) r) t =
      app a (app (app (Algebra.denote .composePair) r) t) := by
  change (Algebra.denote .composeFrom : Behavior) ⬝ a ⬝ r ⬝ t = _
  simp only [Term.composeFrom, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem combinePairs_apply (a b : Behavior) :
    app (app (Algebra.denote .combinePairs) a) b =
      app a (app (Algebra.denote .composeFrom) b) :=
  Algebra.closed_abstract_apply_two _ a b

theorem pairFold_append (ps qs : List PairData) :
    pairFold (ps ++ qs) = pairFold ps ⊔ pairFold qs := by
  induction ps with
  | nil => exact (bot_sup_eq _).symm
  | cons p ps ih =>
    change Algebra.pair p.1 p.2 ⊔ pairFold (ps ++ qs) = _
    rw [ih, pairFold, sup_assoc]

theorem pairFold_le_iff (ps : List PairData) (z : Behavior) :
    pairFold ps ≤ z ↔ ∀ p ∈ ps, Algebra.pair p.1 p.2 ≤ z := by
  induction ps with
  | nil => simp only [pairFold, _root_.bot_le, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  | cons p ps ih =>
    simp only [pairFold, sup_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem pairFold_apply_le_iff (ps : List PairData) (f z : Behavior) :
    app (pairFold ps) f ≤ z ↔ ∀ p ∈ ps, app (app f p.1) p.2 ≤ z := by
  induction ps with
  | nil =>
    simp only [pairFold, bot_apply, _root_.bot_le, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true]
  | cons p ps ih =>
    rw [pairFold, sup_app, pair_apply, sup_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem pairFold_post (ps : List PairData) :
    app (pairFold ps) (Algebra.denote .postPair) = pairFold (ps.map postPair) := by
  induction ps with
  | nil => exact bot_apply _
  | cons p ps ih =>
    rw [pairFold, sup_app, pair_apply, postPair_apply, ih]
    rfl

theorem pairFold_pre (ps : List PairData) :
    app (pairFold ps) (Algebra.denote .prePair) = pairFold (ps.map prePair) := by
  induction ps with
  | nil => exact bot_apply _
  | cons p ps ih =>
    rw [pairFold, sup_app, pair_apply, prePair_apply, ih]
    rfl

theorem pairFold_compose (ps : List PairData) (r t : Behavior) :
    app (pairFold ps) (app (app (Algebra.denote .composePair) r) t) =
      pairFold (ps.map (composePair (r, t))) := by
  induction ps with
  | nil => exact bot_apply _
  | cons p ps ih =>
    rw [pairFold, sup_app, pair_apply, composePair_apply, ih]
    rfl

theorem pairFold_combine (ps qs : List PairData) :
    app (app (Algebra.denote .combinePairs) (pairFold ps)) (pairFold qs) =
      pairFold (ps.flatMap (fun p => qs.map (composePair p))) := by
  rw [combinePairs_apply]
  induction ps with
  | nil => exact bot_apply _
  | cons p ps ih =>
    rw [pairFold, sup_app, pair_apply, composeFrom_apply, pairFold_compose,
      ih, List.flatMap_cons, pairFold_append]

theorem denote_pairList (ps : List (Term × Term)) :
    (Algebra.denote (Term.pairList ps) : Behavior) =
      pairFold (ps.map (fun p => (Algebra.denote p.1, Algebra.denote p.2))) := by
  induction ps with
  | nil => exact denote_bottom
  | cons p ps ih =>
    change app (app (Algebra.denote .j) (Algebra.pair _ _)) _ = _
    rw [j_apply, ih]
    rfl

theorem pairStep_apply (a : Behavior) : app (Algebra.denote .pairStep) a = pairStep a := by
  change (Algebra.denote .pairStep : Behavior) ⬝ a = _
  simp only [Term.pairStep, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Algebra.j_apply, denote_pairList]
  rfl

theorem pairStep_fold (ps : List PairData) : pairStep (pairFold ps) = pairFold (nextPairs ps) := by
  rw [pairStep, pairFold_post, pairFold_pre, pairFold_combine]
  simp only [nextPairs, pairFold_append]

theorem unfold_pairStep (n : Nat) :
    unfold (Algebra.denote .pairStep) n = pairFold (pairApproximants n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unfold, ih, pairStep_apply, pairStep_fold]
    rfl

theorem generatedPairs_le_iff (z : Behavior) :
    generatedPairs ≤ z ↔ ∀ n p, p ∈ pairApproximants n → Algebra.pair p.1 p.2 ≤ z := by
  rw [generatedPairs, fixed_le_iff_unfold]
  simp only [unfold_pairStep, pairFold_le_iff]

theorem generatedPairs_apply_le_iff (f z : Behavior) :
    app generatedPairs f ≤ z ↔
      ∀ n p, p ∈ pairApproximants n → app (app f p.1) p.2 ≤ z := by
  rw [generatedPairs, fixed_app_le_iff_unfold]
  simp only [unfold_pairStep, pairFold_apply_le_iff]

theorem denote_generatedPairs : (Algebra.denote .generatedPairs : Behavior) = generatedPairs := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote .pairStep) = _
  exact leastFixedPoint_apply _

end Observation.Behavior
end Hstar
