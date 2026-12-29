module

public import Hstar.Oracle.EnumerationBasis
public import Hstar.Oracle.SelectableTrees
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Two case equations suffice for the generated interpretation

A decoder recognizes a seed and recovers the argument of a constructor.
Those two equations supply point selectors, a parameterized fold, a left
inverse and a discriminator. A partial application of the binary tree
constructor gives a family of examples.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow
open Generation Basis ClosedLambda

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "C" => embed (Algebra.denote Term.c)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

/-- The decoder returns the first handler at the seed. At a constructed
value it passes the original input to the second handler. -/
structure Splits (z s k : Completion) : Prop where
  seed : app k z = K
  next : comp k s = R

namespace Splits
variable {z s k : Completion}

/-- Apply handlers after the decoder. -/
def inspect (k p q : Completion) := comp (Trees.casesOf p q) k

theorem inspect_seed (h : Splits z s k) (p q : Completion) :
    app (inspect k p q) z = p := by
  rw [inspect, comp_apply, h.seed, Trees.casesOf, comp_apply, box_at, box_at, k_apply]

theorem inspect_next (h : Splits z s k) (p q x : Completion) :
    app (inspect k p q) (app s x) = app q x := by
  rw [inspect, comp_apply, ← comp_apply k, h.next, Trees.casesOf, comp_apply, box_at, box_at]
  approximate_completion
  exact Behavior.inr_apply _ _ _

/-- Each finite constructor path needs just one selector. -/
def probe (k : Completion) : ℕ → Completion
  | 0 => inspect k I BOT
  | n + 1 => inspect k BOT (probe k n)

theorem probe_run (h : Splits z s k) (n m : ℕ) :
    app (probe k n) (run z s m) = if n = m then I else BOT := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rw [probe, run, h.inspect_seed, ite_eq_left rfl]
    | succ m => rw [probe, run, h.inspect_next, bot_apply, ite_eq_right (Nat.zero_ne_add_one m)]
  | succ n ih =>
    cases m with
    | zero => rw [probe, run, h.inspect_seed, ite_eq_right (Nat.succ_ne_zero n)]
    | succ m => simp only [probe, run, h.inspect_next, ih, Nat.succ.injEq]

theorem selectable (h : Splits z s k) : Selectable (fun x => ∃ n, run z s n = x) := by
  rintro _ ⟨n, rfl⟩
  refine ⟨probe k n, by rw [h.probe_run, ite_eq_left rfl], ?_⟩
  rintro _ ⟨m, rfl⟩ ne
  rw [h.probe_run, ite_eq_right (show n ≠ m from fun eq => ne (eq ▸ rfl))]

/-- Parameters are decoder, recursive call, initial value function, action,
shared parameter and input. -/
def body : Expr (Fin 6) :=
  v5 ⋆ v0 ⋆ (v3 ⋆ v1) ⋆ (.const .b ⋆ (.const .c ⋆ v2 ⋆ v1) ⋆ (v4 ⋆ v3 ⋆ v2 ⋆ v1))

def stepTerm : Term :=
  Expr.closeFin body.bindFin.bindFin.bindFin.bindFin.bindFin.bindFin

def fold (k : Completion) := app Y (app (embed (Algebra.denote stepTerm)) k)

theorem fold_at (k f h x y : Completion) :
    app (app (concrete.foldWith (fold k) f h) x) y =
      app (app (app k y) (app f x))
        (comp (app (app C h) x) (app (concrete.foldWith (fold k) f h) x)) := by
  have fix : fold k = app (app (embed (Algebra.denote stepTerm)) k) (fold k) := by
    unfold fold
    approximate_completion
    rw [Behavior.leastFixedPoint_apply, ← Behavior.fixed_unfold]
  conv_lhs => rw [fix]
  change app (app (app (app (app (app (embed (Algebra.denote stepTerm)) k) (fold k)) f) h) x) y =
    app (app (app k y) (app f x)) (comp (app (app C h) x) (app (app (app (fold k) f) h) x))
  approximate_completion
  change Behavior.app (Behavior.app (Behavior.app (Behavior.app
    (Behavior.app (Behavior.app (lam6 body) _) _) _) _) _) _ = _
  unfold body
  beta

theorem isFold (hs : Splits z s k) : IsFold z s (fold k) := by
  constructor
  · intro f h x
    rw [fold_at, hs.seed, k_apply]
  intro f h x y
  rw [fold_at, ← comp_apply k, hs.next]
  have right (a b : Completion) : app (app (app R y) a) b = app b y := by
    approximate_completion
    exact Behavior.inr_apply _ _ _
  rw [right, comp_apply, tran_apply]

theorem back (h : Splits z s k) : comp (inspect k BOT I) s = I := by
  apply ext_app
  intro x
  rw [comp_apply, h.inspect_next]

theorem tag (h : Splits z s k) : comp (inspect k BOT TOP) s = app K TOP := by
  apply ext_app
  intro x
  rw [comp_apply, h.inspect_next, top_apply, k_apply]

/-- A uniform family of Horn clauses. Distribute the two equations in
`Splits` as premises over the fields of both structures. The largest rule
then uses the three presentation variables and two callback variables. -/
def Uniform (V : Completion → Prop) : Prop :=
  ∀ z s k, Splits z s k →
    concrete.FoldRules V (member (orbit z s)) (guard (orbit z s)) z s (orbit z s) (fold k) ∧
    concrete.FreeData V (member (orbit z s)) (guard (orbit z s)) z s (orbit z s)
      (inspect k BOT I) (inspect k BOT TOP)

/-- All the clauses are sound simultaneously, even for completed constructors. -/
theorem uniform_valid : Uniform Valid := by
  intro z s k h
  let D := fun x => ∃ n, run z s n = x
  have hz : D z := ⟨0, rfl⟩
  have hn : ∀ x, D x → D (app s x) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  have he := orbit_enumerates z s
  have hd := member_decodes he h.selectable
  have hg := guard_exact he h.selectable
  have hi := h.selectable.isolated
  exact ⟨FoldRules.sound hd hg hi hz hn h.isFold,
    (unequal_iff_isolated hd).mpr hi, (valid_at_value hd _).mpr hz,
    (valid_unaryOn hd _).mpr hn, (covers_iff_subset hg hi he (fun _ => id)).mpr
      (fun _ => id), h.back, h.inspect_seed BOT TOP, h.tag⟩

/-- The lower bound is a proof translation for every closed predicate.
The case equations select the interpretation. -/
theorem translation {V : Completion → Prop} (hv : Uniform V) (h : Splits z s k)
    {q : Power.Pred []} (proof : Power.Deriv .full q) :
    V (transPred (Enumerated.language z s (fold k)) q) :=
  Enumerated.translation (hv z s k h).1 (hv z s k h).2 proof

theorem closed (h : Splits z s k) : (Enumerated.language z s (fold k)).Closed Valid :=
  presented_closed (uniform_valid z s k h).1 (uniform_valid z s k h).2

/-- The original two Scott constructors use the identity decoder. -/
theorem identity : Splits K R I :=
  ⟨identity_apply _, concrete.left _⟩

/-- The fixed tree branch can have any left child. The decoder ignores
that child and the leaf payload. -/
def spineDecoder := Trees.casesOf (app K K) (app K R)

theorem tree (a l : Completion) :
    Splits (app Trees.leaf a) (app Trees.fork l) spineDecoder := by
  constructor
  · rw [spineDecoder, Trees.cases_leaf, k_apply]
  apply ext_app
  intro x
  rw [comp_apply, spineDecoder, Trees.cases_fork, k_apply]

theorem tree_closed (a l : Completion) :
    (Enumerated.language (app Trees.leaf a) (app Trees.fork l) (fold spineDecoder)).Closed Valid :=
  (tree a l).closed

end Splits
end Hstar.Observation.Completion.Shallow
