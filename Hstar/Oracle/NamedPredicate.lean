module

public import Hstar.Oracle.FirstOrderNative

/-! # Naming a unary formula and retaining both signs

Four one-variable rules relate a predicate and its negative to the two
propositions. Signed rule compilation can then use the new predicate
alongside ordinary equations, order, strictness and closure.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed Sequent
namespace Named
variable (k : Tag) (p : Term → Form 0)

def bridges :=
  unary (.yes k) (fun t => claim (p t)) ++
  unary (.no k) (fun t => claim (p t).neg)

def Correct := ∀ t, k.read (DataTerms.value t) ↔ (p t).true concrete

theorem sound (h : Correct k p) : Certified (bridges k p) := by
  refine (certify_unary (p := Claim.yes k) (q := fun t => claim (p t))
    (fun t => (h t).trans claim_iff.symm)).append (certify_unary ?_)
  intro t
  exact (not_congr (h t)).trans (claim_iff (p := (p t).neg)).symm

def test (j : Tag) (x : Term) := if j = k then p x else NativeLaw.test j x

def read : Claim → Form 0
  | .yes j x => test k p j x
  | .no j x => (test k p j x).neg
  | x => NativeLaw.read x

def Supports : Claim → Prop
  | .yes j _ | .no j _ => j = k ∨ j = .strict ∨ j = .closure
  | _ => True

def Fragment (r : Work.Rule) := Supports k r.output ∧ ∀ a ∈ r.inputs, Supports k a

def formula (r : Form 0) : Signed.Formula :=
  ⟨r.term,r.read lit (lit ∘ Fin.elim0),Form.erase_read _ _⟩

def reading : Reading where
  read a := formula (read k p a)
  signs := by
    intro x y h
    cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem unary_iff {r t : Term → Claim} (h : unary r t ⊆ s) (x : Term) :
    Proves s (r x) ↔ Proves s (t x) := by
  constructor
  · exact fun u => .fire (h (.head _)) (fun _ => x)
      (fun _ i => (List.mem_singleton.mp i).symm ▸ u)
  exact fun u => .fire (h (.tail _ (.head _))) (fun _ => x)
    (fun _ i => (List.mem_singleton.mp i).symm ▸ u)

def inputs : List Claim → Form 0
  | [] => .eq (.lit .bottom) (.lit .bottom)
  | x :: t => (read k p x).meet (inputs t)

theorem spelling (xs : List Claim) :
    (inputs k p xs).term = ((reading k p).hypotheses xs).term := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg₂ Formal.push (rfl : (read k p x).term = _) ih

def In (o : Ops A) (a : Claim) := (read k p a).true o

def Sound (o : Ops A) (r : Work.Rule) := r.inputs.Forall (In k p o) → In k p o r.output

theorem inputs_iff (o : Ops A) (xs : List Claim) :
    (inputs k p xs).true o ↔ xs.Forall (In k p o) := by
  induction xs with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.forall_iff_forall_mem,List.forall_mem_cons,← List.forall_iff_forall_mem,← ih]
    rfl

variable (d : core b ⊆ s) (n : Native.bridges ⊆ s) (j : bridges k p ⊆ s)
include d n j

theorem interprets {x : Claim} (u : Supports k x) : (reading k p).Interprets s x := by
  have plain {y : Claim} (i : Native.Supported y) (e : read k p y = NativeLaw.read y) :
      (reading k p).Interprets s y := by
    change Proves s y ↔ Proves s (seq Flat.Spell.top (read k p y).term)
    rw [e,NativeLaw.spelling]
    exact Native.interprets d n i
  cases x with
  | eq | le | nle => exact plain trivial rfl
  | yes l x =>
    by_cases e : l = k
    · subst l
      change Proves s _ ↔ Proves s (claim (test k p k x))
      rw [test,ite_eq_left rfl]
      exact unary_iff (r := Claim.yes k) (t := fun t => claim (p t))
        (fun _ i => j (List.mem_append_left _ i)) x
    exact plain (Or.resolve_left u e) (ite_eq_right e)
  | no l x =>
    by_cases e : l = k
    · subst l
      change Proves s _ ↔ Proves s (claim (test k p k x).neg)
      rw [test,ite_eq_left rfl]
      exact unary_iff (r := Claim.no k) (t := fun t => claim (p t).neg)
        (fun _ i => j (List.mem_append_right _ i)) x
    exact plain (Or.resolve_left u e) (congrArg Form.neg (ite_eq_right e))

theorem linked {x : Claim} (u : Supports k x) : (reading k p).Linked s x := by
  intro t i y e
  apply interprets k p (List.Subset.trans d i) (List.Subset.trans n i) (List.Subset.trans j i)
  rcases e with rfl|e
  · exact u
  cases e <;> exact u

variable (q : wiring ⊆ s)

omit n j in
include q in
theorem step {r : Work.Rule}
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Sound k p o r) :
    Proves s ((reading k p).statement r) := by
  change Proves s (seq ((reading k p).hypotheses _).term (read k p r.output).term)
  rw [← spelling]
  apply (proof_iff d Fin.elim0 (inputs k p r.inputs) (read k p r.output)).mpr
  have := countable
  apply consequence lit (reads d).logic
  intro w u
  let _ : Nonempty w.Domain := ⟨w.name (.const (lit .k))⟩
  rw [show u = Fin.elim0 by funext i; exact i.elim0]
  exact fun e => h (FirstOrder.interprets d q w) ((inputs_iff k p _ _).mp e)

include q in
theorem compile {w : Bundle} (u : ∀ c ∈ w, ∀ σ, Fragment k (c σ))
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ c ∈ w, ∀ σ, Sound k p o (c σ)) : Conservative s w := by
  apply Reading.conserve (m := reading k p) d
  intro c i σ
  have f := u c i σ
  exact ⟨step k p d q fun m => h m c i σ,linked k p d n j f.1,
    fun x t => linked k p d n j (f.2 x t)⟩

end Named
end Hstar.Observation.Completion.Reflection.FirstOrder
