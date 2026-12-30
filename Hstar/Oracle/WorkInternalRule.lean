module

public import Hstar.Oracle.WorkConservation
public import Hstar.Oracle.WorkAvailable

/-! # One internal proof eliminates every signed orientation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed
open Flat Sequent
open Delta (Program Plain code)
local notation "Q" => Cell Plain
local notation "T" => trivialQ Plain

/-- A finite term together with its logical reading. -/
structure Formula where
  term : Term
  query : Q
  correct : erase query = code term

namespace Formula
def eq (x y : Term) : Formula :=
  ⟨Spell.atom x y,Cell.eq (code x) (code y),erase_eq ..⟩
def unit : Formula :=
  eq (.app .k .bottom) (.app .k .bottom)
def neg (x : Formula) : Formula :=
  ⟨Spell.neg x.term,x.query.neg,by rw [erase_neg,x.correct]; rfl⟩
def meet (x y : Formula) : Formula :=
  ⟨Formal.push x.term y.term,x.query.meet y.query,by
    rw [erase_meet,x.correct,y.correct]; rfl⟩

def states (p q : Formula) := seq p.term q.term
def theoremOf (q : Formula) := unit.states q
end Formula

/-- A signed literal is interpreted by a formula. Each opposite is a logical negation. -/
structure Reading where
  read : Claim → Formula
  signs : ∀ {x y}, Opposite x y →
    (read x).query.neg = (read y).query ∨ (read y).query.neg = (read x).query

namespace Reading
variable (m : Reading)
def hypotheses : List Claim → Formula
  | [] => .unit
  | x :: xs => (m.read x).meet (hypotheses xs)
def statement (r : Rule) := (m.hypotheses r.inputs).states (m.read r.output)

def Interprets (s : Bundle) (p : Claim) :=
  Proves s p ↔ Proves s (m.read p).theoremOf

/-- A proof under any extension may use the bridges on both signs. -/
def Linked (s : Bundle) (p : Claim) :=
  ∀ t, s ⊆ t → ∀ a, (a = p ∨ Opposite p a) → m.Interprets t a

def Evidence (s : Bundle) (r : Rule) :=
  Proves s (m.statement r) ∧ m.Linked s r.output ∧ ∀ p ∈ r.inputs, m.Linked s p

def relation (s : Bundle) := entail (Raw.relation (available s))

theorem translate {b : Bool} {s : Bundle} (d : core b ⊆ s) (p q : Formula) :
    Proves s (p.states q) ↔ relation s p.query q.query := by
  rw [Formula.states,entails d,relation,entail,p.correct,q.correct]

variable {m} {s : Bundle} {p q : Claim}
theorem read_neg {R : Q → Q → Prop} (c : Logic R) (d : Opposite p q) :
    R (m.read p).query.neg (m.read q).query ∧ R (m.read q).query (m.read p).query.neg := by
  rcases m.signs d with e|e
  · rw [e]
    exact ⟨c.refl _,c.refl _⟩
  rw [← e]
  exact ⟨c.stable _,c.twice _⟩

theorem gather {R : Q → Q → Prop} (c : Logic R) {h : Q} {l : List Claim}
    (d : ∀ p ∈ l, R h (m.read p).query) : R h (m.hypotheses l).query := by
  induction l with
  | nil => exact c.truth _
  | cons x xs ih =>
    exact c.pair (d x (.head _)) (ih fun y j => d y (.tail _ j))

/-- A single implication handles even a repeated premise in a reverse step. -/
theorem infer {R : Q → Q → Prop} (c : Logic R) {r : Rule} {l : List Claim}
    (h : R (m.hypotheses r.inputs).query (m.read r.output).query)
    (d : Direction r l q) (i : ∀ a ∈ l, R T (m.read a).query) :
    R T (m.read q).query := by
  cases d with
  | forward => exact c.trans (gather c i) h
  | @reverse x _ u j k a =>
    have f := c.trans (i u (.head _)) (read_neg (m := m) c k).2
    apply c.trans _ (read_neg (m := m) c j).1
    apply (c.negation _ _).mpr
    refine c.trans (c.pair (c.trans (c.left _ _) f) (c.trans (gather c ?_) h)) (c.clash _)
    intro y z
    by_cases e : y = x
    · subst y
      exact c.right _ _
    exact c.trans (c.left _ _) (i y (.tail _ (List.mem_filter.mpr ⟨z,bne_iff_ne.mpr e⟩)))

private theorem coverage {t : Bundle} {r : Rule} {l : List Claim}
    (e : m.Evidence s r) (d : Direction r l q) (i : s ⊆ t) :
    m.Interprets t q ∧ ∀ a ∈ l, m.Interprets t a := by
  cases d with
  | forward => exact ⟨e.2.1 _ i _ (.inl rfl),fun x j => e.2.2 x j _ i _ (.inl rfl)⟩
  | reverse j k a =>
    refine ⟨e.2.2 _ a _ i _ (.inr j),?_⟩
    intro x z
    rcases List.mem_cons.mp z with rfl|z
    · exact e.2.1 _ i _ (.inr k)
    exact e.2.2 x (List.mem_filter.mp z).1 _ i _ (.inl rfl)

theorem apply_rule {b : Bool} {t : Bundle} (h : core b ⊆ s) (i : s ⊆ t)
    {r : Rule} (e : m.Evidence s r) {l : List Claim} (d : Direction r l p)
    (j : ∀ x ∈ l, Proves t x) : Proves t p := by
  have a := coverage e d i
  have u := List.Subset.trans h i
  have c : Logic (relation t) := (reads u).toSteps.logic
  apply a.1.mpr
  apply (translate u .unit _).mpr
  exact infer c ((translate u _ _).mp (lift i e.1)) d (fun x h' =>
    (translate u .unit _).mp ((a.2 x h').mp (j x h')))

theorem conserve {b : Bool} (h : core b ⊆ s) {w : Bundle}
    (e : ∀ c ∈ w, ∀ σ, m.Evidence s (c σ)) : Conservative s w := by
  apply iff_local.mpr
  intro c j σ l a d
  exact apply_rule h (fun _ k => List.mem_append_left _ k) (e c j σ) d (fun _ g => given s g)

end Reading
end Signed

end Hstar.Observation.Completion.Reflection.Work
