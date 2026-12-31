module

public import Hstar.KernelQuote.Codec
public import Hstar.KernelQuote.Search

/-! # Effective checking with exact rejection of malformed candidates -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open PartrecCompiler
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-! ## A program reading the number of its own structural input -/

noncomputable section
namespace Numbering

/-- The numerical convention is used only inside a computability proof. -/
def applyCode := lam2
  (.const .inr ⋆ (.const .inr ⋆ (.const .inr ⋆ (cst pairC ⋆ v1 ⋆ v0))))

theorem apply_num (f x : Term) :
    applyCode ◇ num (encodeTerm f) ◇ num (encodeTerm x) = num (encodeTerm (f ▹ x)) := by
  have h (a b : Behavior) : applyCode ◇ a ◇ b =
      val .inr ◇ (val .inr ◇ (val .inr ◇ (pairC ◇ a ◇ b))) := by
    unfold applyCode
    beta
  rw [h,pair_num]
  rfl

def branch := lam3 (cst applyCode ⋆
  (cst applyCode ⋆ cst (num (encodeTerm .quotedNode)) ⋆ (v2 ⋆ v1)) ⋆ (v2 ⋆ v0))
def step := lam2 (v0 ⋆ cst (num (encodeTerm .k)) ⋆ (cst branch ⋆ v1))
def read := fixed step

theorem step_apply (r t : Behavior) :
    step ◇ r ◇ t = t ◇ num (encodeTerm .k) ◇ (branch ◇ r) := by
  unfold step
  beta

theorem branch_apply (r a b : Behavior) :
    branch ◇ r ◇ a ◇ b =
      applyCode ◇ (applyCode ◇ num (encodeTerm .quotedNode) ◇ (r ◇ a)) ◇ (r ◇ b) := by
  unfold branch
  beta

theorem read_tree (t : QuotedTree) :
    read ◇ quoteTree t = num (encodeTerm (Term.quoteTree t)) := by
  induction t with
  | leaf => rw [read,fixed_unfold,step_apply,quotedLeaf_apply]; rfl
  | node a b ha hb =>
    rw [read,fixed_unfold,step_apply,quoteTree_node_apply,branch_apply,← read,
      ha,hb,apply_num,apply_num]
    rfl

end Numbering
end

/-! ## An exact criterion for compiling positive observations of a quotation -/

section
variable {α : Type}

/-- The numbered inputs are the original finite programs. Off-image behavior is free. -/
def EnumerableOn (q : α → Term) (P : α → Prop) : Prop :=
  ∃ R : ℕ → Prop, REPred R ∧ ∀ x, R (encodeTerm (q x)) ↔ P x

/-- One uniform finite observer must work in every sound extension. -/
def Observable (q : α → Term) (P : α → Prop) : Prop :=
  ∃ f : Term, ∀ {s : Bundle}, Head.rules ⊆ s → Certified s →
    ∀ x, Proves s (.nle (f ▹ q x) BOT) ↔ P x

theorem has_machine {R : ℕ → Prop} (h : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ n, (c.eval n).Dom ↔ R n := by
  unfold REPred at h
  obtain ⟨c,e⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (h.map (Computable.const (0 : ℕ)).to₂))
  refine ⟨c,fun n => ?_⟩
  rw [e]
  simp [Part.dom_iff_mem]

theorem compiled_live (c : Nat.Partrec.Code) (n : ℕ) :
    compile c ◇ num n ≠ ⊥ ↔ (c.eval n).Dom := by
  rw [compile_spec]
  refine ⟨fun h => by_contra fun j => h (natCode.val_of_not_dom j),num_val_ne_bot⟩

theorem compile_observation (c : Codec α) (P : α → Prop) :
    EnumerableOn c.term P → Observable c.term P := by
  rintro ⟨R,h,k⟩
  obtain ⟨m,e⟩ := has_machine h
  refine ⟨(termOf (compile m)).comp (termOf Numbering.read), fun i j x => ?_⟩
  rw [Head.exact i j,app_value,comp_apply,denote_termOf,denote_termOf]
  change compile m ◇ (Numbering.read ◇ quoteTree (c.put x)) ≠ ⊥ ↔ _
  rw [Numbering.read_tree,compiled_live,e]
  exact k x

theorem observable_re {q : α → Term} {P : α → Prop} :
    Observable q P → EnumerableOn q P := by
  rintro ⟨f,h⟩
  let pre := fun n => Nat.pair (encodeTerm f) n + 3
  have hp : Primrec pre :=
    Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const _) Primrec.id) (Primrec.const 3)
  refine ⟨fun n => ConvergesCode (pre n), ?_, fun x => ?_⟩
  · exact (show Partrec _ from convergence_re).comp hp.to_comp
  rw [← h (s := Head.rules) (fun _ a => a) Head.certified, Head.computes
    (s := Head.rules) (fun _ a => a) Head.certified]
  constructor
  · rintro ⟨t,e,k⟩
    have d : t = f ▹ q x := encodeTerm_injective e
    rwa [d] at k
  intro k
  exact ⟨_,rfl,k⟩

theorem observable_iff (c : Codec α) (P : α → Prop) :
    Observable c.term P ↔ EnumerableOn c.term P :=
  ⟨observable_re,compile_observation c P⟩
end

/-! ## Uniform proof checking includes every malformed candidate -/

def identityTree : Codec QuotedTree := ⟨id,some,fun _ => rfl⟩

variable {α β : Type} (goals : Codec α) (proofs : Codec β) (R : α → β → Prop)

def requests := goals.pair identityTree

def AcceptsTree (x : α × QuotedTree) := ∃ p, proofs.put p = x.2 ∧ R x.1 p

/-- The only assumption about the source checker. Arbitrary proof inputs are in scope. -/
def Effective : Prop := EnumerableOn (requests goals).term (AcceptsTree proofs R)

/-- Supply exactly one pair to the observer, without evaluating either argument. -/
def curry (f : Term) : Term :=
  Expr.closeFin (.const f ⋆ (.const .quotedNode ⋆ v1 ⋆ v0)).bindFin.bindFin

theorem curry_apply (f : Term) (g p : Behavior) :
    val (curry f) ◇ g ◇ p = val f ◇ quotedNode g p := by
  simp only [curry, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

def Verifies (f : Term) :=
  ∀ {s : Bundle}, Head.rules ⊆ s → Certified s → ∀ g w,
    Proves s (.nle (f ▹ goals.term g ▹ Term.quoteTree w) BOT) ↔
      ∃ p, proofs.put p = w ∧ R g p

theorem build_verifier (h : Effective goals proofs R) :
    ∃ f, Verifies goals proofs R f := by
  obtain ⟨f,hf⟩ := compile_observation (requests goals) (AcceptsTree proofs R) h
  refine ⟨curry f,fun i j g w => ?_⟩
  rw [Head.exact i j,app_value,app_value,curry_apply]
  have a := hf i j (g,w)
  rw [Head.exact i j,app_value] at a
  exact a

variable {goals proofs R} {f : Term} (h : Verifies goals proofs R f)
include h

theorem Verifies.check {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : α) (p : β) :
    Proves s (.nle (f ▹ goals.term g ▹ proofs.term p) BOT) ↔ R g p := by
  refine (h i j g (proofs.put p)).trans ⟨?_,fun k => ⟨p,rfl,k⟩⟩
  rintro ⟨x,e,k⟩
  rwa [proofs.injective e] at k

theorem Verifies.search {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : α) :
    Proves s (.nle (search f ▹ goals.term g) BOT) ↔ ∃ p, R g p := by
  rw [search_iff i j]
  constructor
  · rintro ⟨w,k⟩
    obtain ⟨p,_,e⟩ := (h i j g w).mp k
    exact ⟨p,e⟩
  rintro ⟨p,k⟩
  exact ⟨_,(h.check i j g p).mpr k⟩

end Hstar.KernelQuote
