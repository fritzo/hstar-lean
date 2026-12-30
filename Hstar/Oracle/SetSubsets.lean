module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.UniqueFix
public import Hstar.Oracle.InsertionSets
public import Hstar.Oracle.MemberQuantifiers

/-! # A universal test over all subsets of an insertion tree
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

open DataPrograms DataTerms Generation Generation.Trees ClosedLambda
local notation "S" => embed (Algebra.denote Term.s)
local notation "B" => embed (Algebra.denote Term.b)
local notation "ap" => Behavior.app
variable {α : Type} {A : DataPrograms α}

def forkTerm : Term := .comp (.app .b .k) .pair

/-- At insertion, test each subset twice, with and without the inserted member. -/
def partsExpr : Expr (Fin 2) :=
  .const DataTerms.dispatch ⋆ (.const .b ⋆ v0 ⋆ .const .inl) ⋆
    (.const .b ⋆ v1 ⋆ (.const .b ⋆ (.const .s ⋆ v0) ⋆
      (.const .b ⋆ (.const .b ⋆ v0) ⋆ .const forkTerm)))

def partsStep := Expr.closeFin partsExpr.bindFin.bindFin

def partsTerm : Term := .app .leastFixedPoint partsStep

def parts := value partsTerm

theorem unfold_parts (p : Completion) :
    app parts p = casesOf (comp p leaf)
      (comp parts (comp (app S p) (comp (app B p) fork))) := by
  have e : parts = app (value partsStep) parts := by
    have k : parts = app Y (value partsStep) := (value_app _ _)
    rw [k,← UniqueFix.unfold]
  conv_lhs => rw [e]
  rw [← dispatch_at]
  have k : value forkTerm = fork := by
    rw [forkTerm,value_comp,value_app]
    rfl
  rw [← k]
  unfold value DataPrograms.dispatch leaf
  approximate_completion
  change ap (ap (lam2 partsExpr) _) _ = _
  unfold partsExpr
  beta

theorem parts_empty (p : Completion) (i : α) :
    app (app parts p) (empty A i).val = app p (empty A i).val := by
  rw [unfold_parts,empty,cases_leaf,comp_apply]

theorem parts_add (p : Completion) (x y : A.Nodes) :
    app (app parts p) (add x y).val =
      app (app parts (app (app S p) (comp p (app fork x.val)))) y.val := by
  conv_lhs => rw [unfold_parts]
  rw [add,cases_fork,comp_apply,comp_apply,comp_apply]
  rfl

private theorem all_insert {U : Type} (P : Set U → Prop) (s : Set U) (x : U) :
    (∀ t ⊆ s, P t ∧ P (insert x t)) ↔ ∀ t ⊆ insert x s, P t := by
  constructor
  · intro h t ht
    by_cases e : x ∈ t
    · have k : t \ {x} ⊆ s := by
        intro z hz
        exact (ht hz.1).resolve_left hz.2
      have v : insert x (t \ {x}) = t := by
        apply Set.Subset.antisymm (Set.insert_subset e Set.sdiff_subset)
        intro z hz
        by_cases a : z = x
        · exact Or.inl a
        exact Or.inr ⟨hz,a⟩
      exact v ▸ (h _ k).2
    exact (h t (fun z hz => (ht hz).resolve_left (fun k => e (k ▸ hz)))).1
  intro h t ht
  exact ⟨h _ (ht.trans (Set.subset_insert _ _)),h _ (Set.insert_subset_insert ht)⟩

theorem parts_signal (x : A.Nodes) (p : Completion) (P : Set (Universe A) → Prop)
    (h : ∀ z : A.Nodes, Signals (app p z.val) (P (members (obj z)))) :
    Signals (app (app parts p) x.val) (∀ t ⊆ members (obj x), P t) := by
  induction x using Insertion.induction generalizing p P with
  | e i =>
    rw [parts_empty,members_empty]
    apply (h (empty A i)).congr
    simp [members_empty]
  | a x y _ ih =>
    rw [parts_add,members_add]
    refine (ih _ (fun t => P t ∧ P (insert (obj x) t)) ?_).congr (all_insert _ _ _)
    intro z
    rw [subs_apply,comp_apply]
    have k := h (add x z)
    rw [members_add] at k
    exact (h z).and k

end Hstar.Observation.Completion.Insertion
