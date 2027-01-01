module

public import Hstar.KernelQuote.Selectors
import Hstar.Oracle.CompletedLimits
public import Hstar.KernelQuote.Separation
import Hstar.KernelQuote.Frontier

/-! # Finite cases as literal program application

The input type supplies a case eliminator. A branch can contain any program,
including a residual quotation. Equality of two tables reduces exactly to
equality of corresponding branches, both semantically and in the Horn theory.
-/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)
open Development (spine spine_le)
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "S" => Term.s

open Polynomial (substExpr)

/-- The holes in the case tree are indexed by actual Lean values. -/
structure Cases (α : Type) where
  lit : α → Term
  tree : Expr α
  run : ∀ v x, Reduces (tree.eval v ▹ lit x) (v x)
  apart : ∀ {x y}, x ≠ y → Apart (lit x) (lit y)

namespace Cases
variable {α : Type} (A : Cases α) {s : Bundle}

def tab (v : α → Term) : Term := A.tree.eval v

theorem map (R : Term → Term → Prop) (r : ∀ t, R t t)
    (ap : ∀ {f g a b}, R f g → R a b → R (f ▹ a) (g ▹ b))
    {p q : α → Term} (h : ∀ x, R (p x) (q x)) : R (A.tab p) (A.tab q) := by
  unfold tab
  induction A.tree with
  | var => exact h _
  | const => exact r _
  | app _ _ i j => exact ap i j

theorem plug {δ : Type} (v : α → Expr δ) (env : δ → Term) (t : Expr α) :
    (substExpr v t).eval env = t.eval (fun x => (v x).eval env) := by
  induction t with
  | var => rfl
  | const => rfl
  | app _ _ i j => exact congrArg₂ Term.app i j

theorem order (x y : α) : value (A.lit x) ≤ value (A.lit y) ↔ x = y := by
  constructor
  · intro h
    by_contra n
    exact ((A.apart n).negative (s := Spine.rules) (fun _ j => j)).sound Spine.certified h
  rintro rfl
  exact le_rfl

theorem signed (i : Spine.rules ⊆ s) (j : Certified s) (x y : α) :
    Proves s (.nle (A.lit x) (A.lit y)) ↔ x ≠ y :=
  ⟨fun h e => h.sound j ((A.order x y).mpr e),fun n => (A.apart n).negative i⟩

theorem proved (i : Spine.rules ⊆ s) (j : Nontrivial s) (x y : α) :
    Proves s (.eq (A.lit x) (A.lit y)) ↔ x = y := by
  constructor
  · intro e
    by_contra n
    exact j ((A.apart n).collapse i e)
  rintro rfl
  exact .refl _

theorem branch (p : α → Term) (x : α) :
    app (value (A.tab p)) (value (A.lit x)) = value (p x) := by
  rw [← value_app]
  exact (Spine.reduce (s := Spine.rules) (fun _ j => j) (A.run p x)).sound Spine.certified

theorem tab_le (p q : α → Term) :
    value (A.tab p) ≤ value (A.tab q) ↔ ∀ x, value (p x) ≤ value (q x) := by
  constructor
  · intro h x
    rw [← A.branch,← A.branch q]
    exact app_mono h le_rfl
  exact A.map (fun a b => value a ≤ value b) (fun _ => le_rfl)
    (by intro f g x y h k; rw [value_app,value_app]; exact app_mono h k)

theorem tab_eq (p q : α → Term) :
    value (A.tab p) = value (A.tab q) ↔ ∀ x, value (p x) = value (q x) := by
  simp only [le_antisymm_iff,tab_le,forall_and]

/-- No extensionality rule is needed, even when the leaves are opaque. -/
theorem tab_proved (i : Spine.rules ⊆ s) (p q : α → Term) :
    Proves s (.eq (A.tab p) (A.tab q)) ↔ ∀ x, Proves s (.eq (p x) (q x)) :=
  ⟨fun h x => .trans (.symm (Spine.reduce i (A.run p x)))
    (.trans (.ap h (.refl _)) (Spine.reduce i (A.run q x))),
    A.map (fun a b => Proves s (.eq a b)) Proves.refl Proves.ap⟩

/-! ## A closed program for the quotient on already compiled functions -/

/-- Rebuild a function from its answers on the literals of the domain.
The result programs can have any type or representation. -/
def restrict : Term :=
  let leaf (x : α) : Expr (Option Empty) := .app (.var none) (.const (A.lit x))
  (substExpr leaf A.tree).abstractOptimized.close

theorem restrict_run (f : Term) :
    Reduces (A.restrict ▹ f) (A.tab fun x => f ▹ A.lit x) := by
  unfold restrict Expr.close tab
  refine (Nameless.beta_step ..).trans ?_
  rw [plug]
  exact .refl

theorem restrict_apply (f : Term) (x : α) :
    Reduces (A.restrict ▹ f ▹ A.lit x) (f ▹ A.lit x) :=
  ((A.restrict_run f).app_left _).trans (A.run ..)

theorem restrict_tab (p : α → Term) :
    Reduces (A.restrict ▹ A.tab p) (A.tab p) :=
  (A.restrict_run _).trans (A.map Reduces (fun _ => .refl)
    (fun a b => Reduces.app a b) (A.run p))

theorem restrict_proved (i : Spine.rules ⊆ s) (f g : Term) :
    Proves s (.eq (A.restrict ▹ f) (A.restrict ▹ g)) ↔
      ∀ x, Proves s (.eq (f ▹ A.lit x) (g ▹ A.lit x)) := by
  rw [← A.tab_proved i]
  have l := Spine.reduce i (A.restrict_run f)
  have r := Spine.reduce i (A.restrict_run g)
  exact ⟨fun h => .trans (.symm l) (.trans h r),fun h => .trans l (.trans h (.symm r))⟩

theorem restrict_le (f g : Term) :
    value (A.restrict ▹ f) ≤ value (A.restrict ▹ g) ↔
      ∀ x, value (f ▹ A.lit x) ≤ value (g ▹ A.lit x) := by
  have r (a : Term) : value (A.restrict ▹ a) = value (A.tab fun x => a ▹ A.lit x) :=
    (Spine.reduce (s := Spine.rules) (fun _ j => j) (A.restrict_run a)).sound Spine.certified
  rw [r,r,A.tab_le]

theorem restrict_eq (f g : Term) :
    value (A.restrict ▹ f) = value (A.restrict ▹ g) ↔
      ∀ x, value (f ▹ A.lit x) = value (g ▹ A.lit x) := by
  simp only [le_antisymm_iff,restrict_le,forall_and]

theorem idempotent (i : Spine.rules ⊆ s) (f : Term) :
    Proves s (.eq (A.restrict ▹ (A.restrict ▹ f)) (A.restrict ▹ f)) :=
  (A.restrict_proved i ..).mpr fun x => Spine.reduce i (A.restrict_apply f x)

/-- On a subsingleton, erase the input entirely. -/
def single [Subsingleton α] (a : α) : Cases α where
  lit _ := I
  tree := .app (.const K) (.var a)
  run v x := by rw [Subsingleton.elim x a]; exact .single (.k ..)
  apart h := (h (Subsingleton.elim ..)).elim

/-- Supply a fixed argument to the incoming function. -/
def atArg (x : Term) := S ▹ I ▹ (K ▹ x)

private theorem atArg_run (x f : Term) : Reduces (atArg x ▹ f) (f ▹ x) :=
  .head (.s ..) ((identity_apply _).app (.single (.k ..)))

def bool : Cases Bool where
  lit b := if b then K else K ▹ I
  tree := .app (.app (.const S) (.app (.const (S ▹ I)) (.app (.const K) (.var true))))
    (.app (.const K) (.var false))
  run v b := by
    refine .head (.s ..) ((Reduces.app (atArg_run ..) (.single (.k ..))).trans ?_)
    cases b
    · exact .head (.app_left (.k ..) _) (identity_apply _)
    exact .single (.k ..)
  apart := by
    intro x y h a b
    cases x <;> cases y <;> try contradiction
    · exact ⟨[b,a],.head (.app_left (.k ..) _) (identity_apply _),.single (.k ..)⟩
    exact ⟨[a,b],.single (.k ..),.head (.app_left (.k ..) _) (identity_apply _)⟩

/-! ## When can all functions be tabulated? -/

/-- List the branches actually used in the compiled case tree. -/
def inputs : Expr α → List α
  | .const _ => []
  | .var a => [a]
  | .app f x => inputs f ++ inputs x

private theorem agree (p q : α → Term) (t : Expr α) (h : ∀ x ∈ inputs t, p x = q x) :
    t.eval p = t.eval q := by
  induction t with
  | const => rfl
  | var x => exact h x (.head _)
  | app _ _ i j =>
    exact congrArg₂ Term.app (i fun x m => h x (List.mem_append_left _ m))
      (j fun x m => h x (List.mem_append_right _ m))

/-- Every input must actually occur, even if case selection computes
arbitrarily before returning a branch. -/
theorem covers (x : α) : x ∈ inputs A.tree := by
  classical
  by_contra bad
  let p (a : α) := bool.lit (decide (a = x))
  let q (_ : α) := bool.lit false
  have e : A.tab p = A.tab q := agree p q A.tree fun a h => by
    simp [p,q,show a ≠ x from fun k => bad (k ▸ h)]
  have d := (A.tab_eq p q).mp (congrArg value e) x
  have k := (bool.order (decide (x = x)) false).mp d.le
  simp at k

def decEq : DecidableEq α := fun x y =>
  decidable_of_iff (A.lit x = A.lit y)
    ⟨fun e => (A.order x y).mp (congrArg value e).le,congrArg A.lit⟩

@[instance_reducible] def finite : Fintype α :=
  letI := A.decEq
  Fintype.ofList (inputs A.tree) A.covers

/-- Build a curried selector from any explicit finite numbering. -/
def feed (t : Expr α) : List α → Expr α
  | [] => t
  | x :: xs => feed (.app (.app (.const S) t) (.app (.const K) (.var x))) xs

theorem feed_run (v : α → Term) (x : Term) (xs : List α) (t : Expr α) :
    Reduces ((feed t xs).eval v ▹ x) (spine (t.eval v ▹ x) (xs.map v)) := by
  induction xs generalizing t with
  | nil => exact .refl
  | cons y ys ih =>
    refine (ih _).trans (spine_le ?_ _)
    exact .head (.s ..) (Reduces.app .refl (.single (.k ..)))

def enumerated {n : Nat} (e : Fin n ≃ α) : Cases α where
  lit x := Table.projection (e.symm x)
  tree := feed (.const I) (List.ofFn e)
  run v x := by
    refine (feed_run ..).trans ((spine_le (identity_apply _) _).trans ?_)
    rw [List.map_ofFn]
    simpa only [Function.comp_apply,e.apply_symm_apply] using
      Table.projection_reduce (e.symm x) (v ∘ e)
  apart := by
    intro x y h a b
    let v := fun i => if i = e.symm x then a else b
    refine ⟨List.ofFn v,?_,?_⟩
    · simpa [v] using Table.projection_reduce (e.symm x) v
    simpa [v,h.symm] using Table.projection_reduce (e.symm y) v

theorem exists_iff : Nonempty (Cases α) ↔ Finite α := by
  constructor
  · rintro ⟨a⟩
    let _ := a.finite
    exact Finite.of_fintype α
  intro h
  let _ := Fintype.ofFinite α
  exact ⟨enumerated (Fintype.equivFin α).symm⟩


/-! ## Dependent functions as inputs

To branch on a function, ask for its values in turn. At each stage the
branch selected by the answer receives the original function again.
There is no need for an initial element of any fiber.
-/

section
variable {ι : Type} {β : ι → Type} (D : Cases ι) (B : ∀ x, Cases (β x))

/-- A function literal needs case analysis only on the input. -/
def arrow {γ : ι → Sort*} (q : ∀ x, γ x → Term) (f : ∀ x, γ x) : Term :=
  D.tab fun x => q x (f x)

theorem apply {γ : ι → Sort*} (q : ∀ x, γ x → Term) (f : ∀ x, γ x) (x : ι) :
    Reduces (D.arrow q f ▹ D.lit x) (q x (f x)) := D.run _ _

/-- Compiler correctness for one implementation, tested only on valid inputs. -/
def Computes (f : ∀ x, β x) (r : Term) :=
  ∀ x, Reduces (r ▹ D.lit x) ((B x).lit (f x))

theorem arrow_apart {f g : ∀ x, β x} {r t : Term}
    (fr : D.Computes B f r) (gs : D.Computes B g t) (h : f ≠ g) :
    Apart r t := by
  obtain ⟨x,k⟩ := not_forall.mp (mt funext h)
  intro a b
  obtain ⟨p,l,r⟩ := (B x).apart k a b
  exact ⟨D.lit x :: p,(spine_le (fr x) p).trans l,(spine_le (gs x) p).trans r⟩

variable [DecidableEq ι]

def extend {xs : List ι} (x : ι) (b : β x) (t : ∀ y, y ∈ xs → β y) :
    ∀ y, y ∈ x :: xs → β y := fun y h =>
  if e : y = x then e.symm ▸ b else t y ((List.mem_cons.mp h).resolve_left e)

def scan {δ : Type} : (xs : List ι) → ((∀ y, y ∈ xs → β y) → Expr δ) → Expr δ
  | [], v => .app (.const K) (v (fun _ h => nomatch h))
  | x :: xs, v =>
    let next := substExpr (fun b => scan xs fun t => v (extend x b t)) (B x).tree
    .app (.app (.const S) (.app (.app (.const S) (.app (.const K) next))
      (.const (atArg (D.lit x))))) (.const I)

theorem scan_run {δ : Type} (env : δ → Term) {f : ∀ x, β x} {r : Term}
    (computes : D.Computes B f r) (xs : List ι) (v : (∀ y, y ∈ xs → β y) → Expr δ) :
    Reduces ((D.scan B xs v).eval env ▹ r) ((v fun x _ => f x).eval env) := by
  induction xs with
  | nil =>
    rw [scan,show (fun (x : ι) (_ : x ∈ ([] : List ι)) => f x) = (fun _ h => nomatch h)
      from funext fun _ => funext fun h => nomatch h]
    exact .single (.k ..)
  | cons x xs ih =>
    simp only [scan,Expr.eval,plug]
    refine .head (.s ..) ((Reduces.app ?_ (identity_apply _)).trans (ih (fun t => v (extend x (f x) t)) |>.trans ?_))
    · refine .head (.s ..) (Reduces.app (.single (.k ..)) ((atArg_run ..).trans (computes x)) |>.trans ?_)
      exact (B x).run _ _
    have e : extend (xs := xs) x (f x) (fun y _ => f y) = fun y _ => f y := by
      funext y _
      rw [extend]
      split
      · subst y; rfl
      rfl
    rw [e]

end

/-- Choose one implementation per *value*. The calling convention alone
suffices for use at every higher type. No table need occur in the literal. -/
def piWith {β : α → Type} (B : ∀ x, Cases (β x)) (impl : (∀ x, β x) → Term)
    (correct : ∀ f, A.Computes B f (impl f)) : Cases (∀ x, β x) :=
  letI := A.decEq
  { lit := impl
    tree := A.scan B (inputs A.tree) fun t => .var fun x => t x (A.covers x)
    run v f := A.scan_run B v (correct f) (inputs A.tree) _
    apart := A.arrow_apart B (correct _) (correct _) }

/-- A finite program can choose the canonical representative from the
answers of any implementation. No source syntax or equality test is needed. -/
theorem canonicalize {β : α → Type} (B : ∀ x, Cases (β x)) (impl : (∀ x, β x) → Term)
    (correct : ∀ f, A.Computes B f (impl f)) {f : ∀ x, β x} {r : Term}
    (a : A.Computes B f r) :
    Reduces ((A.piWith B impl correct).tab impl ▹ r) (impl f) := by
  let _ := A.decEq
  exact A.scan_run B impl a (inputs A.tree) (fun t => .var fun x => t x (A.covers x))

/-- The default implementation tabulates the answers. -/
def pi {β : α → Type} (B : ∀ x, Cases (β x)) : Cases (∀ x, β x) :=
  A.piWith B (A.arrow fun x => (B x).lit) (fun f => A.apply _ f)

/-- Two implementations of one value agree after restriction even
when the untyped programs have incompatible behavior elsewhere. -/
theorem interchangeable {β : α → Type} (B : ∀ x, Cases (β x))
    (i : Spine.rules ⊆ s) {f g : ∀ x, β x} {r t : Term}
    (a : A.Computes B f r) (b : A.Computes B g t) (j : Nontrivial s) :
    Proves s (.eq (A.restrict ▹ r) (A.restrict ▹ t)) ↔ f = g := by
  rw [A.restrict_proved i]
  constructor
  · intro h
    exact funext fun x => ((B x).proved i j _ _).mp
      (.trans (.symm (Spine.reduce i (a x))) (.trans (h x) (Spine.reduce i (b x))))
  rintro rfl x
  exact .trans (Spine.reduce i (a x)) (.symm (Spine.reduce i (b x)))

end Cases
end Hstar.KernelQuote
