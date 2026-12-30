module

public import Hstar.Oracle.FreshOrbit
import Hstar.Oracle.FreshFormation
import Hstar.Oracle.FreshInduction

/-! # A Horn calculus on pairs of ranked programs

The variables of the clauses are programs, ranks and queries. No
source context, logical layout, eigenvariable or evaluation premise
occurs in a clause. Soundness is at the selectable orbit of any split
presentation. The later finite presentation handles conversion costs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Small
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Ctx Pred)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

variable {z s k : Completion} {d : Query} {r : Query → Query → Prop}

/-- This interface can also be implemented by a relation with more rules. -/
structure Rules (r : Query → Query → Prop) (z s k : Completion) (d : Query) : Prop
    extends Logic r, Constructors r d z s where
  total : Total r d (previous k)
  collect : Collection r d

inductive Derive (z s k : Completion) (d : Query) : Query → Query → Prop where
  | refl (p) : Derive z s k d p p
  | trans {p q t} : Derive z s k d p q → Derive z s k d q t → Derive z s k d p t
  | pull {p q} : Derive z s k d p q → ∀ x, Derive z s k d (p.pull x) (q.pull x)
  | left (p q : Query) : Derive z s k d (p.meet q) p
  | right (p q : Query) : Derive z s k d (p.meet q) q
  | pair {p q t} : Derive z s k d p q → Derive z s k d p t → Derive z s k d p (q.meet t)
  | intro (p : Query) (n f) : Derive z s k d ((p.pull tl).meet (challenge n f)) fail →
      Derive z s k d p ⟨n + 1, f⟩
  | elim (p : Query) (n f) : Derive z s k d p ⟨n + 1, f⟩ →
      Derive z s k d ((p.pull tl).meet (challenge n f)) fail
  | raise (f) : Derive z s k d ⟨0,f⟩ ⟨1,promote 0 f⟩
  | lower (f) : Derive z s k d ⟨1,promote 0 f⟩ ⟨0,f⟩
  | truth (p) : Derive z s k d p unit
  | diagonal : Derive z s k d unit (Query.eq I I)
  | replace (p : Query) :
      Derive z s k d ((Query.eq fst snd).meet (p.pull (keep snd))) (p.pull (keep fst))
  | seed : Derive z s k d unit (d.pull (app K z))
  | next : Derive z s k d d (d.pull s)
  | cases (p q : Query) : Derive z s k d p (q.pull (start z)) →
      Derive z s k d (extend d p) (q.pull (advance s)) → Derive z s k d p (bound d q)
  | total : Derive z s k d (step d (previous k)) (bound d (test I))
  | collect (q p : Query) : Derive z s k d ((agreement d q).pull pack) (p.pull tl) →
      Derive z s k d unit p

theorem rules (z s k : Completion) (d : Query) : Rules (Derive z s k d) z s k d where
  refl := Derive.refl
  trans := Derive.trans
  pull := Derive.pull
  left := Derive.left
  right := Derive.right
  pair := Derive.pair
  fresh p n f := ⟨Derive.elim p n f,Derive.intro p n f⟩
  raise := Derive.raise
  lower := Derive.lower
  truth := Derive.truth
  diagonal := Derive.diagonal
  replace := Derive.replace
  seed := Derive.seed
  next := Derive.next
  cases := Derive.cases
  total := Derive.total
  collect q p := Derive.collect q p

theorem Derive.least {p q : Query} (a : Derive z s k d p q) (c : Rules r z s k d) : r p q := by
  induction a with
  | refl => exact c.refl _
  | trans _ _ i j => exact c.trans i j
  | pull _ x i => exact c.pull i x
  | left => exact c.left _ _
  | right => exact c.right _ _
  | pair _ _ i j => exact c.pair i j
  | intro _ _ _ _ i => exact (c.fresh _ _ _).mpr i
  | elim _ _ _ _ i => exact (c.fresh _ _ _).mp i
  | raise => exact c.raise _
  | lower => exact c.lower _
  | truth => exact c.truth _
  | diagonal => exact c.diagonal
  | replace => exact c.replace _
  | seed => exact c.seed
  | next => exact c.next
  | cases _ _ _ _ i j => exact c.cases _ _ i j
  | total => exact c.total
  | collect q _ _ i => exact c.collect q _ i

theorem rules_model (h : Splits z s k) : Rules Implies z s k (domain (orbit z s)) where
  toLogic := logicModel
  toConstructors := constructors_model h
  total := previous_total h
  collect := by
    apply collection_model
    have e : (domain (orbit z s)).Accepts = (fun x => ∃ n, run z s n = x) :=
      funext fun x => propext (orbit_domain h x)
    rw [e]
    exact h.selectable

theorem Derive.sound (h : Splits z s k) {p q : Query}
    (a : Derive z s k (domain (orbit z s)) p q) : Implies p q :=
  a.least (rules_model h)

theorem consistent (h : Splits z s k) :
    ¬ Derive z s k (domain (orbit z s)) unit fail :=
  fun a => fail_at z (a.sound h _ (unit_at _))

local notation "L" => language z s k d

theorem Rules.hilbert (c : Rules r z s k d) (h : Splits z s k)
    {Γ : Ctx} {q : Query} (a : Proof L (Splits.fold k) Unrestricted Γ q) :
    r (context d Γ) q := by
  have i := c.inducts h c.cases c.total
  exact c.translate h (c.forms h c.toConstructors i c.collect) i (fun _ => c.collect _) a

theorem Rules.full (c : Rules r z s k d) (h : Splits z s k)
    {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    r (context d Γ) ((L).translate p) :=
  c.hilbert h ((L).full (iterations _ _ _) a)

theorem full (h : Splits z s k) (d : Query)
    {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    Derive z s k d (context d Γ) ((language z s k d).translate p) :=
  (rules z s k d).full h a

theorem closed (h : Splits z s k) (d : Query)
    {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    Derive z s k d unit (encoded (context d Γ) ((language z s k d).translate p)) :=
  ((rules z s k d).flatten _ _).mpr (full h d a)

end Hstar.Observation.Completion.Reflection.Small
