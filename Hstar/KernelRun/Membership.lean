module

public import Hstar.KernelRun.Exclusion
public import Hstar.KernelRun.Uniform
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # Proof-directed application on subtypes

An equality of restricted tables needs refutations only at inputs where
the answers differ. A call needs a positive witness and compatibility of
the two searches. Unknown inputs need neither kind of evidence.
-/

@[expose] public section
namespace Hstar.KernelRun.Domain

variable {α : Type} {β : α → Type}

/-! ## Source proof terms -/

/-- The proof obligations for equality, indexed by the original input.
For a proof search, E x means a refutation was found. -/
def Agrees (E : α → Prop) (f g : ∀ x, β x) := ∀ x, f x ≠ g x → E x

def onSubtype (P : α → Prop) (f : ∀ x, β x) (x : Subtype P) := f x.val

/-- Elimination needs no decision procedure. -/
theorem refute {P : α → Prop} {f g : ∀ x, β x}
    (h : onSubtype P f = onSubtype P g) (x : α) (d : f x ≠ g x) : ¬ P x :=
  fun a => d (congrFun h ⟨x,a⟩)

/-- Construct the source equality from exactly the required refutations.
Only the outputs need decidable equality. -/
theorem assemble (P : α → Prop) (f g : ∀ x, β x)
    (dec : ∀ x, Decidable (f x = g x)) (h : Agrees (fun x => ¬ P x) f g) : onSubtype P f = onSubtype P g := by
  funext x
  cases dec x.val with
  | isTrue e => exact e
  | isFalse d => exact (h x.val d x.property).elim

theorem agrees_pointwise (E : α → Prop) : Pointwise (Agrees (β := β) E) := by
  refine ⟨⟨fun _ _ d => (d rfl).elim, fun h x d => h x (Ne.symm d), ?_⟩,?_⟩
  · intro f g h a b x d
    by_cases e : f x = g x
    · exact b x fun k => d (e.trans k)
    exact a x e
  exact fun a k x d => a x fun e => d (congrArg (k x) e)

open KernelQuote
open Observation (Behavior)
open Observation.Completion.Reflection.Work
open Observation.Completion.DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "val" => (Algebra.denote (D := Behavior))
local notation "BOT" => Term.bottom

variable (A : Cases α) {s : Bundle}

/-- One exclusion program on the ambient type. We only ask that the two
implementations reduce correctly at inputs without a known refutation. -/
theorem equality (i : Native.base Exclusion.laws ⊆ s) (j : Certified s)
    (B : ∀ x, Cases (β x)) (E : α → Prop) (t : Term)
    (test : ∀ x, val (t ▹ A.lit x) ≠ ⊥ ↔ E x)
    (p q : ∀ x, β x) (f g : Term)
    (u : ∀ x, ¬ E x → Reduces (f ▹ A.lit x) ((B x).lit (p x)))
    (v : ∀ x, ¬ E x → Reduces (g ▹ A.lit x) ((B x).lit (q x))) :
    let r := Exclusion.restrict A t
    (Proves s (.eq (r ▹ f) (r ▹ g)) ↔ Agrees E p q) ∧
    (value (r ▹ f) = value (r ▹ g) ↔ Agrees E p q) := by
  let D := fun (_ : ℕ) x => ¬ E x
  have b : Bounds A D s (fun _ => Exclusion.restrict A t) :=
    Exclusion.bounds A D i j (t := fun _ => t) (fun _ => .refl)
      fun _ x => (test x).trans not_not.symm
  have k := Bounds.literals A D (Head.basic (Exclusion.head i)) j b B 0 f g
    (fun x _ => p x) (fun x _ => q x) u v
  have eq : (fun x (_ : ¬ E x) => p x) = (fun x _ => q x) ↔ Agrees E p q :=
    ⟨fun h x d => by_contra fun a => d (congrFun (congrFun h x) a),
      fun h => funext fun x => funext fun a => by_contra fun d => a (h x d)⟩
  exact ⟨k.1.trans eq,k.2.trans eq⟩

namespace Membership
open Observation.Completion
local notation "I" => Term.identity

/-- A live test that kills DIV q makes the join with DIV q redundant. -/
def restore : Native.Law :=
  ⟨[.nle (.var 0) (.const BOT),
    .eq (.app (.var 0) (.app (.const .div) (.var 1))) (.const BOT)],
    .eq (.app (.const .j) (.app (.const .div) (.var 1))) (.const I)⟩

def laws := restore :: Exclusion.laws

theorem certified : Certified (Native.base laws) := by
  refine certified_cons ?_ Exclusion.certified
  intro σ h
  have a := List.forall_iff_forall_mem.mp h
  have live : ¬ value (σ 0) ≤ value BOT := a _ (.head _)
  have zero : value (σ 0 ▹ (.div ▹ σ 1)) = value BOT := a _ (.tail _ (.head _))
  rw [DataTerms.value_bot] at live
  rw [value_app,value_app,Reflection.Merge.value_div,DataTerms.value_bot] at zero
  have e := (Reflection.Merge.switch zero).resolve_left fun b => live b.le
  change value (.j ▹ (.div ▹ σ 1)) = value I
  apply ext_app
  intro x
  rw [value_app,value_app,Reflection.Merge.value_div,e,Reflection.Complement.div_zero]
  exact (j_apply _ _).trans ((sup_eq_right.mpr (embed_bot_le x)).trans (Observation.Completion.identity_apply x).symm)

variable (i : Native.base laws ⊆ s)
include i

theorem core : Native.base Exclusion.laws ⊆ s := fun _ m => i (.tail _ m)

theorem unmask {p q : Term} (m : Proves s (.nle p BOT))
    (h : Proves s (.eq (p ▹ (.div ▹ q)) BOT)) :
    Proves s (.eq (.j ▹ (.div ▹ q)) I) := by
  have l : restore.family ∈ s := i (.head _)
  exact .fire l (Spine.args p q q) fun _ e => by
    cases e with
    | head => exact m
    | tail _ t => cases t with
      | head => exact h
      | tail _ v => cases v

omit i in
/-- A single comparison for the entire ambient type. -/
def compatible (p q : Term) : Claim :=
  .eq (A.tab fun x => p ▹ A.lit x ▹ (.div ▹ (q ▹ A.lit x))) (A.tab fun _ => BOT)

theorem call {p q : Term} (cert : Proves s (compatible A p q)) (f : Term) (x : α)
    (m : Proves s (.nle (p ▹ A.lit x) BOT)) :
    Proves s (.eq (Exclusion.restrict A q ▹ f ▹ A.lit x) (f ▹ A.lit x)) := by
  have b := Head.basic (Exclusion.head (core i))
  have atX := (A.tab_proved b _ _).mp cert x
  exact .trans (Spine.reduce b (Exclusion.apply ..)) (.trans (.ap (unmask i m atX) (.refl _))
    (Spine.reduce b (Hstar.identity_apply _)))

omit i in
/-- Strictness of the membership test suffices. It need not be a total
Boolean, or even return the same nonzero value on every success. -/
theorem compatible_iff (p q : Term)
    (strict : ∀ x, value (p ▹ A.lit x ▹ BOT) = value BOT) :
    (compatible A p q).True ↔
      ∀ x, val (p ▹ A.lit x) ≠ ⊥ → ¬ val (q ▹ A.lit x) ≠ ⊥ := by
  rw [compatible,Claim.True,A.tab_eq]
  apply forall_congr'
  intro x
  rw [← Head.nonzero,← Head.nonzero,Claim.True,Claim.True]
  have h := strict x
  rw [value_app _ BOT,DataTerms.value_bot] at h
  rw [value_app _ (.div ▹ _),value_app .div,Reflection.Merge.value_div,DataTerms.value_bot]
  constructor
  · intro d m e
    exact (Reflection.Merge.switch d).elim (fun t => m t.le) (fun t => e t.le)
  intro no
  by_cases k : value (p ▹ A.lit x) ≤ embed (⊥ : Behavior)
  · rw [le_antisymm k (embed_bot_le _),bot_apply]
  have e := le_antisymm (not_not.mp (no k)) (embed_bot_le _)
  rw [e,Reflection.Complement.div_zero,h]

/-- A table can also be checked one branch at a time. -/
theorem compatible_proved (p q : Term) :
    Proves s (compatible A p q) ↔
      ∀ x, Proves s (.eq (p ▹ A.lit x ▹ (.div ▹ (q ▹ A.lit x))) BOT) :=
  A.tab_proved (Head.basic (Exclusion.head (core i))) _ _

/-- One successful witness exports a signed separation of two functions.
No membership proof occurs in the two restricted terms. -/
theorem separate {p q : Term} (cert : Proves s (compatible A p q)) (f g : Term) (x : α)
    (m : Proves s (.nle (p ▹ A.lit x) BOT))
    (a : Proves s (.nle (f ▹ A.lit x) (g ▹ A.lit x))) :
    Proves s (.nle (Exclusion.restrict A q ▹ f) (Exclusion.restrict A q ▹ g)) :=
  Spine.lift (Head.basic (Exclusion.head (core i))) (z := A.lit x)
    (.nle a (.symm (call A i cert f x m)) (.symm (call A i cert g x m)))

end Membership

/-! ## From actual proof checking to the two tests -/

namespace Membership

open Observation.Completion
open Observation.Behavior (quoteTree)

/-- A finite table of open proof searches, one per ambient input.
A successful check must be strict for the compatibility test. -/
structure Finds (t : Term) (P : α → Prop) : Prop where
  live : ∀ x, val (t ▹ A.lit x) ≠ ⊥ ↔ P x
  strict : ∀ x, value (t ▹ A.lit x ▹ BOT) = value BOT

variable {A} {P N : α → Prop} {p q : Term}

theorem Finds.disjoint (yes : Finds A p P) (no : Finds A q N) :
    (compatible A p q).True ↔ ∀ x, P x → ¬ N x := by
  simp only [compatible_iff A p q yes.strict,yes.live,no.live]

theorem Finds.apply (yes : Finds A p P) (i : Native.base laws ⊆ s) (j : Certified s)
    (h : Proves s (compatible A p q)) (x : α) (m : P x) (f : Term) :
    Proves s (.eq (Exclusion.restrict A q ▹ f ▹ A.lit x) (f ▹ A.lit x)) :=
  call A i h f x ((Head.exact (Exclusion.head (core i)) j _).mpr ((yes.live x).mpr m))

variable {n : Nat} (d : Tape.Controller n)

/-- Every successful finite-machine trace returns identity. The entire
search therefore lies below identity, even with many witnesses. -/
theorem search_le (g : QuotedTree) :
    value (search d.verifier ▹ Term.quoteTree g) ≤ value Term.identity := by
  rw [value,app_value,search,KernelQuote.comp_apply,Generate.all_le]
  intro w
  rw [Tape.Controller.verifier,curry_apply,KernelQuote.comp_apply]
  change embed (Behavior.app (val d.machine.program)
    (Behavior.app (val Wire.tape) (quoteTree (.node g w)))) ≤ _
  rw [Wire.tape_apply,Machine.program,KernelQuote.comp_apply,Machine.boot_spec]
  by_cases h : d.machine.Accepts (Wire.word (Wire.bits (.node g w)))
  · rw [Block.result _ _ h]
    exact le_rfl
  rw [Block.failure _ _ h]
  exact embed_bot_le _

variable (A)

/-- The tree checker and the goals are the only inputs to the compiler. -/
def queries (check : Term) (goals : α → Program) :=
  A.tab fun x => search check ▹ program.term (goals x)

theorem finds (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (h : ∀ t, d.Accepts (Wire.bits t) ↔ Wire.driver sig env fuel depth (Wire.bits t) = true)
    (goals : α → Program) :
    Finds A (queries A d.verifier goals)
      (fun x => ∃ w, Accepted sig env fuel depth (goals x) w) := by
  have read (x : α) : value (queries A d.verifier goals ▹ A.lit x) =
      value (search d.verifier ▹ program.term (goals x)) := by
    rw [queries,value_app,Cases.branch]
  constructor
  · intro x
    rw [← Head.nonzero, Claim.True,read]
    have v : Verifies program program (Accepted sig env fuel depth) d.verifier :=
      d.verifies sig env fuel depth h
    exact (Head.nonzero _).trans ((Head.exact (List.Subset.refl _) Head.certified _).symm.trans
      (v.search (List.Subset.refl _) Head.certified _))
  intro x
  rw [value_app _ BOT,read,DataTerms.value_bot]
  exact le_antisymm ((app_mono (search_le d _) le_rfl).trans
    (Observation.Completion.identity_apply _).le) (embed_bot_le _)

end Membership

include A in
/-- A fixed comparison of tables inherits enumerability from the individual
refutation searches. No effective enumeration of all predicates is required. -/
theorem agrees_re (E : ℕ → α → Prop)
    (e : ∀ x, REPred fun n => E n x) (p q : ∀ x, β x) :
    REPred fun n => Agrees (E n) p q := by
  have aux (xs : List α) : REPred fun n => ∀ x ∈ xs, p x ≠ q x → E n x := by
    induction xs with
    | nil =>
      have h : ComputablePred (fun _ : ℕ => True) := ⟨inferInstance,Computable.const true⟩
      exact h.to_re.of_eq fun _ => by simp
    | cons x xs ih =>
      by_cases d : p x = q x
      · exact ih.of_eq fun n => by simp [d]
      have h := e x
      unfold REPred at h ih
      refine (h.bind (ih.comp Computable.fst).to₂).dom_re.of_eq fun n => ?_
      simp [Part.dom_iff_mem,d]
  exact (aux (Cases.inputs A.tree)).of_eq fun _ => by simp [Agrees,A.covers]

end Hstar.KernelRun.Domain
