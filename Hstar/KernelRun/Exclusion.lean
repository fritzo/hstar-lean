module

public import Hstar.KernelRun.Domain
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Pair.JoinObstruction

/-! # Compiling equality by searching for excluded inputs

Use a successful test to fill a branch with maximal information. Leave an
unresolved input available. This realizes finite pointwise congruences.
-/

@[expose] public section
namespace Hstar.KernelRun.Domain

open KernelQuote PartrecCompiler
open Observation (Behavior)
open Observation.Completion.Reflection.Work
open Observation.Completion.DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "val" => (Algebra.denote (D := Behavior))
local notation "BOT" => Term.bottom

variable {α : Type} (A : Cases α) (D : ℕ → α → Prop) {s : Bundle} (l : List Native.Law)

namespace Exclusion
open Observation.Completion
open Observation.Completion.Reflection.Merge (mask)
open Signed

/-- A successful exclusion test makes the result independent of the branch. -/
def erase : Native.Law :=
  ⟨[.nle (.var 0) (.const BOT)],
    .eq (.app (.app (.const .j) (.app (.const .div) (.var 0))) (.var 1)) (.const .top)⟩

def laws := erase :: Native.head

theorem certified : Certified (Native.base laws) := by
  refine certified_cons ?_ Head.certified
  intro σ h
  have e : ¬ value (σ 0) ≤ value BOT := List.forall_iff_forall_mem.mp h _ (.head _)
  change value (.j ▹ (.div ▹ σ 0) ▹ σ 1) = value .top
  rw [DataTerms.value_bot] at e
  rw [value_app,value_app,value_app,Reflection.Merge.value_div,Reflection.Merge.value_top,
    show value .j = embed (Algebra.denote Term.j) from rfl,Observation.Completion.j_apply,
    (Reflection.Complement.div_top _).mpr (fun k => e k.le),sup_eq_left.mpr (le_embed_top _)]

variable (k : Native.base laws ⊆ s)
section
include k

theorem head : Head.rules ⊆ s := fun _ m => k (.tail _ m)

theorem excluded (j : Certified s) (x y : Term) (h : val x ≠ ⊥) :
    Proves s (.eq (.j ▹ (.div ▹ x) ▹ y) .top) := by
  have m : erase.family ∈ s := k (.head _)
  exact .fire m (Spine.args x y y) fun _ i => by cases i with
    | head => exact (Head.exact (head k) j x).mpr h
    | tail _ t => cases t

end

private theorem mask_run (t f a : Term) :
    Reduces (mask t f ▹ a) (.j ▹ (.div ▹ (t ▹ a)) ▹ (f ▹ a)) :=
  .head (.s ..) (Reduces.app_left ((Hstar.b_apply ..).trans ((Hstar.b_apply ..).app_right _)) _)

/-- Fill excluded branches with maximal information, then tabulate. -/
def restrict (t : Term) := A.restrict.comp (.s ▹ (Term.j.comp (Term.div.comp t)))

private theorem run (t f : Term) :
    Reduces (restrict A t ▹ f) (A.restrict ▹ mask t f) := Hstar.b_apply ..

theorem tabulate (t f : Term) :
    Reduces (restrict A t ▹ f)
      (A.tab fun x => .j ▹ (.div ▹ (t ▹ A.lit x)) ▹ (f ▹ A.lit x)) :=
  (run ..).trans ((A.restrict_run _).trans
    (A.map Reduces (fun _ => .refl) (fun u v => Reduces.app u v) (fun _ => mask_run ..)))

theorem apply (t f : Term) (x : α) :
    Reduces (restrict A t ▹ f ▹ A.lit x)
      (.j ▹ (.div ▹ (t ▹ A.lit x)) ▹ (f ▹ A.lit x)) :=
  (((run A t f).app_left _).trans (A.restrict_apply _ x)).trans (mask_run ..)

/-- An unsuccessful test is semantically invisible on that call. -/
theorem live (t f : Term) (x : α) (h : val (t ▹ A.lit x) = ⊥) :
    value (restrict A t ▹ f ▹ A.lit x) = value (f ▹ A.lit x) := by
  have e := (((run A t f).app_left (A.lit x)).trans (A.restrict_apply _ x))
  have u : value _ = value _ := (Spine.reduce (List.Subset.refl _) e).sound Spine.certified
  rw [u,value_app,Reflection.Merge.mask_at,← value_app,value,h,
    Reflection.Complement.div_zero,sup_eq_right.mpr (embed_bot_le _),value_app]

/-- A single closed term, parameterized only by the table of tests. -/
def compiler (m : Term) := (Term.b ▹ A.restrict).comp
  (Term.s.comp ((Term.b ▹ .j).comp ((Term.b ▹ .div).comp (tests m))))

private theorem compiler_run (m n : Term) :
    Reduces (compiler A m ▹ n) (restrict A (tests m ▹ n)) := by
  have step {t y : Term} (x g : Term) (h : Reduces (g ▹ t) y) :
      Reduces (x.comp g ▹ t) (x ▹ y) := (Hstar.b_apply ..).trans (h.app_right _)
  exact step _ _ (step _ _ (step _ _ (Hstar.b_apply ..)))

include k in
/-- Any exclusion test suffices, including a search for a proof. -/
theorem bounds (j : Certified s) {t r : ℕ → Term}
    (reduceTo : ∀ n, Reduces (r n) (restrict A (t n)))
    (test : ∀ n x, val (t n ▹ A.lit x) ≠ ⊥ ↔ ¬ D n x) :
    Bounds A D s r := by
  have b := Head.basic (head k)
  have reduce (n : ℕ) (f : Term) := Spine.reduce b
    (((reduceTo n).app_left f).trans (run A _ _))
  constructor
  · intro n f g hyp
    refine .trans (reduce n f) (.trans ((A.restrict_proved b ..).mpr ?_) (.symm (reduce n g)))
    intro x
    refine .trans (Spine.reduce b (mask_run ..)) (.trans ?_ (.symm (Spine.reduce b (mask_run ..))))
    by_cases d : D n x
    · exact .ap (.refl _) (hyp x d)
    have h := (test n x).mpr d
    exact .trans (excluded k j _ _ h) (.symm (excluded k j _ _ h))
  intro n x d f
  have r := ((reduceTo n).app_left f).app_left (A.lit x)
  exact Eq.trans ((Spine.reduce b r).sound j) (live A _ f x (by_contra fun a => (test n x).mp a d))

/-- This single fixed calculus reaches the lower bound for literal calls.
The same holds in every sound finite extension. -/
theorem bounds_iff (inc : Native.base laws ⊆ Native.base l) (j : Certified (Native.base l)) :
    (∃ u, Bounds A D (Native.base l) (fun n => u ▹ numTerm n)) ↔
      ∀ x, REPred fun n => ¬ D n x := by
  constructor
  · rintro ⟨u,b⟩
    exact Bounds.negative A D l (Head.basic (head inc)) j
      ((fixed u).ap primrec_encodeNum.to_comp) b
  intro h
  obtain ⟨m,u⟩ := tests_exist A (fun n x => ¬ D n x) h
  refine ⟨compiler A m,bounds A D inc j (t := fun n => tests m ▹ numTerm n)
    (fun n => compiler_run A m _) ?_⟩
  intro n x
  rw [u]
  split
  · next a => exact iff_of_true Behavior.identity_ne_bot a
  next a => exact iff_of_false (fun e => e rfl) a

end Exclusion

/-! ## Recovering the domain from the source equality -/

variable {β : α → Type} (R : (∀ x, β x) → (∀ x, β x) → Prop)

/-- A caller can postprocess the result using the argument at that call.
The caller does not have access to any other result. -/
structure Pointwise : Prop extends Equivalence R where
  map : ∀ {p q}, R p q → ∀ k : ∀ x, β x → β x, R (fun x => k x (p x)) (fun x => k x (q x))

/-- Keep varying coordinates whose value survives every identification.
A constant output carries no information, even when the input is valid. -/
def retained (x : α) :=
  (∃ p q : ∀ x, β x, p x ≠ q x) ∧ ∀ p q, R p q → p x = q x

/-- A single-coordinate change can cross an equality class. -/
def needed (x : α) := ∃ p q, (∀ y, y ≠ x → p y = q y) ∧ ¬ R p q

include A in
/-- Even allowing a decoder of arbitrary complexity, these are exactly
the calls necessary to recover the class. No pointwise assumption. -/
theorem minimal (e : Equivalence R) (S : α → Prop) :
    (∀ p q, (∀ x, S x → p x = q x) → R p q) ↔ ∀ x, needed R x → S x := by
  classical
  constructor
  · rintro suff x ⟨p,q,h,d⟩
    exact by_contra fun no => d (suff _ _ fun y t => h y (fun a => no (a ▸ t)))
  intro sub p q agree
  suffices fixup : ∀ (xs : List α) (f : ∀ x, β x), (∀ x, x ∉ xs → f x = q x) →
      (∀ x, S x → f x = q x) → R f q from
    fixup (Cases.inputs A.tree) p (fun x a => (a (A.covers x)).elim) agree
  intro xs
  induction xs with
  | nil =>
    intro f h _
    rw [show f = q from funext fun x => h x List.not_mem_nil]
    exact e.refl _
  | cons x xs ih =>
    intro f h d
    by_cases a : S x
    · exact ih f (fun y t => if s : y = x then s.symm ▸ d x a else h y (by simp [s,t])) d
    let g := fun y => if y = x then q y else f y
    refine e.trans ?_ (ih g ?_ fun y t => by simp [g,d y t])
    · exact by_contra fun no => a (sub x ⟨f,g,fun y t => by simp [g,t],no⟩)
    intro y t
    by_cases s : y = x
    · simp [g,s]
    simp [g,s,h y (by simp [s,t])]

/-- If a necessary input could change inside a class, an input-dependent
postprocessor could copy that change across the class boundary. -/
theorem Pointwise.keeps (e : Pointwise R) (x : α) (h : needed R x) : retained R x := by
  classical
  obtain ⟨p,q,a,d⟩ := h
  have neq : p x ≠ q x := fun b => d (by
    rw [show p = q from funext fun y => if s : y = x then s.symm ▸ b else a y s]
    exact e.refl _)
  refine ⟨⟨p,q,neq⟩,fun f g r => ?_⟩
  by_contra n
  let k := fun (y : α) (z : β y) => if z = f y then p y else q y
  have v : (fun y => k y (g y)) = q := by
    funext y
    by_cases t : y = x
    · subst y; simp [k,Ne.symm n]
    simp [k,a y t]
  exact d (by simpa only [v,show (fun y => k y (f y)) = p from by funext y; simp [k]] using e.map r k)

theorem retained_needed (x : α) (h : retained R x) : needed R x := by
  classical
  obtain ⟨p,q,d⟩ := h.1
  exact ⟨fun y => if y = x then p y else q y,q,fun _ t => ite_eq_right t,
    fun r => d (by simpa using h.2 _ _ r)⟩

include A in
/-- A direct table is faithful exactly for pointwise congruences. -/
theorem pointwise_iff :
    Pointwise R ↔ ∀ p q, R p q ↔ ∀ x, retained R x → p x = q x := by
  constructor
  · intro e p q
    exact ⟨fun h x k => k.2 p q h, (minimal A R e.toEquivalence _).mpr (e.keeps R) p q⟩
  intro h
  refine ⟨⟨fun f => (h f f).mpr fun _ _ => rfl,
    fun a => (h ..).mpr fun x t => ((h ..).mp a x t).symm,
    fun a b => (h ..).mpr fun x t => ((h ..).mp a x t).trans ((h ..).mp b x t)⟩,?_⟩
  exact fun a k => (h ..).mpr fun x t => congrArg (k x) ((h ..).mp a x t)

variable (E : ℕ → (∀ x, β x) → (∀ x, β x) → Prop)

include A in
/-- One fixed pair of tables per coordinate suffices to recognize erasure.
No search over relations or subsets is needed. -/
theorem discarded (e : ∀ n, Pointwise (E n))
    (eff : ∀ p q, REPred fun n => E n p q) (x : α) :
    REPred fun n => ¬ retained (E n) x := by
  classical
  by_cases h : ∃ p q : ∀ x, β x, p x ≠ q x
  · obtain ⟨p,q,d⟩ := h
    let f := fun y => if y = x then p y else q y
    refine (eff f q).of_eq fun n => ?_
    rw [(pointwise_iff A _).mp (e n)]
    constructor
    · intro k t
      exact d (by simpa [f] using k x t)
    exact fun no y t => ite_eq_right (show y ≠ x from fun a => no (a ▸ t))
  have all : ComputablePred (fun _ : ℕ => True) := ⟨inferInstance,Computable.const true⟩
  exact all.to_re.of_eq fun _ => iff_of_true trivial (fun k => h k.1)

/-- Compile any implementation correct on retained calls. The same quotient
controls equality of behavior and equality proved by a fixed finite theory. -/
def Realizes (B : ∀ x, Cases (β x)) (s : Bundle) (r : ℕ → Term) : Prop :=
  ∀ n (p q : ∀ x, β x) (f g : Term),
    (∀ x, retained (E n) x → Reduces (f ▹ A.lit x) ((B x).lit (p x))) →
    (∀ x, retained (E n) x → Reduces (g ▹ A.lit x) ((B x).lit (q x))) →
    (Proves s (.eq (r n ▹ f) (r n ▹ g)) ↔ E n p q) ∧
    (value (r n ▹ f) = value (r n ▹ g) ↔ E n p q)

/-- Exact scope of erasing all but the retained calls. A caller can pick
arbitrary implementations that agree there, including a common one. -/
theorem realizes_iff (B : ∀ x, Cases (β x))
    (inc : Native.base Exclusion.laws ⊆ Native.base l) (j : Certified (Native.base l)) :
    (∃ u, Realizes A E B (Native.base l) (fun n => u ▹ numTerm n)) ↔
      (∀ n, Pointwise (E n)) ∧ (∀ p q, REPred fun n => E n p q) := by
  constructor
  · rintro ⟨u,h⟩
    have eff : EffectiveTerms (fun n => u ▹ numTerm n) := (fixed u).ap primrec_encodeNum.to_comp
    let t := A.arrow fun x => (B x).lit
    have run (p : ∀ x, β x) (x : α) : Reduces (t p ▹ A.lit x) ((B x).lit (p x)) :=
      A.apply _ p x
    constructor
    · intro n
      apply (pointwise_iff A _).mpr
      intro p q
      refine ⟨fun a x d => d.2 p q a,fun a => ?_⟩
      exact (h n p q (t p) (t p) (fun x _ => run p x)
        (fun x d => by rw [← a x d]; exact run p x)).1.mp (.refl _)
    intro p q
    refine ((eff.ap (fixed (t p))).equations (eff.ap (fixed (t q))) l).of_eq fun n => ?_
    exact (h n p q (t p) (t q) (fun x _ => run p x) (fun x _ => run q x)).1
  rintro ⟨e,eff⟩
  obtain ⟨u,b⟩ := (Exclusion.bounds_iff A (fun n => retained (E n)) l inc j).mpr
    (discarded A E e eff)
  refine ⟨u,fun n p q f g u v => ?_⟩
  have k := Bounds.literals A _ (Head.basic (Exclusion.head inc)) j b B n f g
    (fun x _ => p x) (fun x _ => q x) u v
  have eq : (fun x (_ : retained (E n) x) => p x) = (fun x _ => q x) ↔ E n p q := by
    rw [(pointwise_iff A _).mp (e n)]
    exact ⟨fun a x d => congrFun (congrFun a x) d,fun a => funext fun x => funext (a x)⟩
  exact ⟨k.1.trans eq,k.2.trans eq⟩

end Hstar.KernelRun.Domain
