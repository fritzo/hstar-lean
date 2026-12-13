module

public import Hstar.Oracle.SemisetCheck
public import Hstar.Pomagma.GenericTypes

/-! # Source predicates and semiset operations on the completed observation order

Variables range over arbitrary unions of observation profiles. Only embedded
pure behaviors have spellings. The type generator predicates allow completed
payloads, while the two syntax families retain their finite witnesses.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation
open Completion (embed app)
open GenericTypes (IsGenHandler IsPolyGen)

/-- A closed spelling may use the comparison oracle. -/
def Closed (x : Completion) : Prop := ∃ t : OTerm, Semiset.sem t = x

def SKJDefinable (x : Completion) : Prop := ∃ b, embed b = x

theorem closed_embed (b : Behavior) : Closed (embed b) :=
  ⟨.const b, OTerm.osem_const b⟩

theorem closed_app {f x : Completion} (hf : Closed f) (hx : Closed x) : Closed (app f x) := by
  obtain ⟨u, rfl⟩ := hf
  obtain ⟨v, rfl⟩ := hx
  exact ⟨.app u v, Semiset.sem_app u v⟩

def ofPure (p : Behavior → Prop) (x : Completion) : Prop := ∃ b, p b ∧ embed b = x

def isHandler := ofPure IsGenHandler
def isPolynomial := ofPure IsPolyGen

def additive (f : Completion) : Prop := ∀ x y, app f (x ⊔ y) = app f x ⊔ app f y

def reflectsTop (f : Completion) : Prop :=
  ∀ x, app f x = Top.top → x = Top.top

def isClosure (x : Completion) : Prop := app (embed (Algebra.denote .closure)) x = x

def preservesClosures (f : Completion) : Prop := ∀ x, isClosure x → isClosure (app f x)

def inst (g r s : Completion) : Completion := app (app g r) s

def arrow := inst (embed (Algebra.denote .typeArrow))

/-- The structural variance rules, with arbitrary completed arguments. -/
inductive Variance : Bool → Completion → Prop
  | ret {g} (h : ∀ r s, inst g r s = r) : Variance true g
  | sec {g} (h : ∀ r s, inst g r s = s) : Variance false g
  | const (pol : Bool) {g c} (hc : isClosure c) (h : ∀ r s, inst g r s = c) : Variance pol g
  | arrowOf (pol : Bool) {a b g} : Variance (!pol) a → Variance pol b →
      (∀ r s, inst g r s = arrow (inst a r s) (inst b r s)) → Variance pol g

/-- Positive payloads must also be strict and preserve binary joins. -/
inductive CastGen : Completion → Prop
  | ret {g} (h : ∀ r s, inst g r s = r) : CastGen g
  | const {g c} (hc : isClosure c) (hj : additive c) (hb : app c ⊥ = ⊥)
      (h : ∀ r s, inst g r s = c) : CastGen g
  | arrowOf {a b g} : Variance false a → CastGen b →
      (∀ r s, inst g r s = arrow (inst a r s) (inst b r s)) → CastGen g

/-- The set of spellings is empty outside the pure fragment. -/
def quote (x : Completion) : Completion :=
  Semiset.pack {t | embed (Algebra.denote t) = x}

theorem quote_embed (b : Behavior) : quote (embed b) = Semiset.name b := by
  unfold quote Semiset.name
  congr 1
  ext t
  exact Completion.embedding.injective.eq_iff

def evaluator : Completion := embed (Behavior.box Quoting.EVAL)

def code : Completion := Semiset.sem Semiset.checked

open ClosedLambda in
def binaryBody : Behavior := lam3 (v1 ⋆ (cst (Algebra.denote .b) ⋆ v0 ⋆ v2))

/-- Curry the operation consuming one tree from each packed argument. -/
def binary (op : OTerm) : Completion := Semiset.sem (.app (.const binaryBody) op)

def qapp := binary Semiset.applyRow

theorem binary_apply (op x y : OTerm) :
    app (app (binary op) (Semiset.sem x)) (Semiset.sem y) =
      Semiset.sem (Semiset.binary op x y) := by
  rw [binary, ← Semiset.sem_app, ← Semiset.sem_app]
  apply OTerm.osem_eq_of_forall_interp
  intro o
  simp only [Semiset.binary, OTerm.compTerm, OTerm.interp, binaryBody,
    ClosedLambda.lam3_apply, Algebra.eval, ClosedLambda.eval_cst]
  rfl

open ClosedLambda in
private theorem represented (b : Behavior) :
    Semiset.sem (Semiset.seed (termOf b)) = Semiset.name b := by
  rw [Semiset.seed_spec, denote_termOf]

theorem closed_quote {x : Completion} (h : SKJDefinable x) : Closed (quote x) := by
  obtain ⟨b, rfl⟩ := h
  rw [quote_embed]
  exact ⟨_, represented b⟩

theorem evaluator_quote (b : Behavior) :
    app evaluator (quote (embed b)) = embed b := by
  rw [quote_embed, ← represented b, evaluator,
    ← show Semiset.sem (.const (Behavior.box Quoting.EVAL)) = _ from OTerm.osem_const _,
    ← Semiset.sem_app]
  refine Eq.trans ?_ (Semiset.eval_spec (represented b))
  exact OTerm.osem_eq_of_forall_interp fun _ => Behavior.box_apply _ _

theorem qapp_quote (f x : Behavior) :
    app (app qapp (quote (embed f))) (quote (embed x)) = quote (app (embed f) (embed x)) := by
  rw [Completion.app_embed, quote_embed, quote_embed, quote_embed, ← represented f,
    ← represented x, qapp, binary_apply]
  exact Semiset.qapp_spec (represented f) (represented x)

end Hstar.Pomagma.Completed
