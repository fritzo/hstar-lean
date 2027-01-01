module

public import Hstar.KernelRun.Quotient
public import Hstar.KernelQuote.Replay

/-! # Which Lean expressions may share a program?

A fixed environment supplies equality of canonical expressions. We require
a partial equivalence, compatible with well-typed application. A separate
enumerability hypothesis is needed for the finite classifier. This file
does not identify the relation with any executable Lean kernel.
-/

@[expose] public section
namespace Hstar.KernelRun.LeanEquality

open KernelQuote
open Observation.Completion.Reflection.Work
open Observation.Completion.DataTerms (value)
open Native (base)
local infixl:70 " ▹ " => Term.app

/-- Work over canonical expressions in one environment. Related terms
must have compatible types. Ill-typed terms need not be self-related. -/
structure Theory where
  eq : Lean.Expr → Lean.Expr → Prop
  symm : ∀ {x y}, eq x y → eq y x
  trans : ∀ {x y z}, eq x y → eq y z → eq x z
  parts : ∀ {f x}, eq (.app f x) (.app f x) → eq f f ∧ eq x x
  sub : ∀ {f x g y}, eq f g → eq x y → eq (.app f x) (.app f x) → eq (.app f x) (.app g y)

/-- One nameless quotation under the fixed linker. The extra leaf
distinguishes a quotation from an application of two representations. -/
def block (p : Program) := QuotedTree.node .leaf (program.put p)

/-- Any collection of closed application sites may be left unquoted.
No new treatment of binders or declarations is involved. -/
inductive Spells (s : Signature) : QuotedTree → Lean.Expr → Prop where
  | quoted {x p} : s.quote x = some p → Spells s (block p) (canonical x)
  | app {a b f x} : Spells s a f → Spells s b x → Spells s (.node a b) (.app f x)

variable {s : Signature} {t u : QuotedTree} {x y : Lean.Expr}

theorem Spells.nonempty (a : Spells s t x) : t ≠ .leaf := by cases a <;> simp [block]

theorem Spells.parts {f a : QuotedTree} (h : Spells s (.node f a) x) (hf : f ≠ .leaf) :
    ∃ g b, x = .app g b ∧ Spells s f g ∧ Spells s a b := by
  cases h with
  | quoted => contradiction
  | app i j => exact ⟨_,_,rfl,i,j⟩

theorem Spells.unique (a : Spells s t x) (b : Spells s t y) : x = y := by
  induction a generalizing y with
  | @quoted x p i =>
    generalize e : block p = t at b
    cases b with
    | quoted j =>
      exact (exact_erasure i j).mp (program.injective (QuotedTree.node.inj e).2)
    | app l => exact (l.nonempty (QuotedTree.node.inj e).1.symm).elim
  | app l _ left right =>
    obtain ⟨_,_,rfl,i,j⟩ := b.parts l.nonempty
    exact congrArg₂ Lean.Expr.app (left i) (right j)

/-- A selection policy can stop at any application, including the root.
No traversal into a binder can expose an open subexpression. -/
def cut (s : Signature) (literal : Lean.Expr → Bool) : Lean.Expr → Option QuotedTree
  | .app f x =>
    if literal (.app f x) then do
      return .node (← cut s literal f) (← cut s literal x)
    else block <$> s.quote (.app f x)
  | a => block <$> s.quote a

/-! ## Choosing a boundary cannot change the linked domain -/

section
private def uses {α : Type} (p : α → Prop) : Expr α → Prop
  | .var x => p x
  | .const _ => True
  | .app f x => uses p f ∧ uses p x

private theorem rename_uses {α β : Type} (p : β → Prop) (g : α → β) (e : Expr α) :
    uses p (e.rename g) ↔ uses (p ∘ g) e := by
  induction e <;> simp [Expr.rename,uses, *]

private theorem abs_uses {α : Type} (p : α → Prop) (e : Expr (Option α)) :
    uses p e.abstractOptimized ↔ uses (fun i => i.elim True p) e := by
  have drop {t : Expr (Option α)} {u : Expr α} (h : t.lower = some u) :
      uses (fun i => i.elim True p) t ↔ uses p u := by
    rw [← weaken_lower h,rename_uses]
    rfl
  induction e with
  | var i => cases i <;> simp [Expr.abstractOptimized,uses]
  | const => simp [Expr.abstractOptimized,uses]
  | app f x a b =>
    cases l : f.lower <;> cases r : x.lower <;>
      simp only [Expr.abstractOptimized,l,r,uses,true_and,a,b]
    all_goals first | rw [drop l,drop r] | rw [drop l] | rw [drop r]

private theorem bind_uses (ps : List Input) (i : Input) (e : Expr Input) :
    uses (· ∈ ps) (bindInput i e) ↔ uses (· ∈ i :: ps) e := by
  rw [bindInput,abs_uses,rename_uses]
  have d : (fun a : Input => (if a = i then none else some a).elim True (· ∈ ps)) =
      (· ∈ i :: ps) := by
    funext a
    by_cases h : a = i <;> simp [h]
  rw [← d]
  rfl

private theorem link_iff (ps : List Input) (u : Expr Input) :
    (link ps u).isSome ↔ uses (· ∈ ps) u := by
  have closed (e : Expr Input) : (link.closed e).isSome ↔ uses (· ∈ ([] : List Input)) e := by
    induction e with
    | var | const => simp [link.closed,uses]
    | app f x i j =>
      rw [uses,← i,← j,link.closed]
      cases link.closed f <;> cases link.closed x <;> simp
  rw [link,closed]
  suffices h : ∀ xs : List Input, uses (· ∈ xs) (ps.foldr bindInput u) ↔
      uses (· ∈ ps.reverse ++ xs) u by simpa using h []
  induction ps with
  | nil => simp
  | cons x l ih =>
    intro xs
    rw [List.foldr_cons,bind_uses,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem app_iff (f a : Lean.Expr) :
    (s.quote (.app f a)).isSome ↔ (s.quote f).isSome ∧ (s.quote a).isSome := by
  unfold Signature.quote
  cases h : translate ⟨id,[]⟩ f <;> cases k : translate ⟨id,[]⟩ a <;>
    simp [translate,h,k,link_iff,KernelQuote.tag,KernelQuote.pair,data,uses]

theorem accepts (s : Signature) (literal : Lean.Expr → Bool) (e : Lean.Expr) :
    (cut s literal e).isSome = (s.quote e).isSome := by
  induction e with
  | app f a i j =>
    rw [cut]
    split
    · apply Bool.eq_iff_iff.mpr
      rw [app_iff,← i,← j]
      cases cut s literal f <;> cases cut s literal a <;> simp
    simp
  | _ => simp [cut]

end


theorem cut_spells (literal : Lean.Expr → Bool) (i : cut s literal x = some t) :
    Spells s t (canonical x) := by
  have atom {t : QuotedTree} {x : Lean.Expr} (h : block <$> s.quote x = some t) : Spells s t (canonical x) := by
    obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .quoted a
  induction x generalizing t with
  | app f a l r =>
    rw [cut] at i
    split at i
    · obtain ⟨_,u,k⟩ := Option.bind_eq_some_iff.mp i
      obtain ⟨_,v,k⟩ := Option.bind_eq_some_iff.mp k
      cases Option.some.inj k
      exact .app (l u) (r v)
    exact atom i
  | _ => exact atom i

/-- Only the blocks use the classifier. A selected application costs one
ordinary application and requires no call to a separate evaluator. -/
def emit (p : Term) : QuotedTree → Term
  | .node (.node a b) t => emit p (.node a b) ▹ emit p t
  | t => Action.code p t

theorem emit_app (p : Term) (a : Spells s t x) (u : QuotedTree) :
    emit p (.node t u) = emit p t ▹ emit p u := by cases a <;> rfl

namespace Theory
variable (T : Theory)

def relation (s : Signature) (t u : QuotedTree) :=
  ∃ x y, Spells s t x ∧ Spells s u y ∧ T.eq x y

theorem relation_iff (a : Spells s t x) (b : Spells s u y) :
    T.relation s t u ↔ T.eq x y := by
  refine ⟨?_,fun h => ⟨_,_,a,b,h⟩⟩
  rintro ⟨_,_,i,j,k⟩
  rwa [a.unique i,b.unique j]

theorem congruence (s : Signature) : Action.Congruence (T.relation s) where
  symm := by
    rintro _ _ ⟨_,_,i,j,k⟩
    exact ⟨_,_,j,i,T.symm k⟩
  trans := by
    rintro _ _ _ ⟨_,_,a,b,h⟩ ⟨_,_,c,d,k⟩
    cases b.unique c
    exact ⟨_,_,a,d,T.trans h k⟩
  sub := by
    rintro _ _ _ _ ⟨_,_,a,b,h⟩ ⟨_,_,c,d,k⟩ j
    exact (T.relation_iff (.app a c) (.app b d)).mpr
      (T.sub h k ((T.relation_iff (.app a c) (.app a c)).mp j))

/-- The single effectiveness assumption includes rejection of malformed
raw trees. It is separate from the source equality laws. -/
def Enumerable (s : Signature) := Effective identityTree identityTree (T.relation s)

variable {T} {p : Term}

theorem certified (h : Action.Classifies (T.relation s) p) :
    Certified (base (Native.Quotient.laws p)) :=
  Native.Quotient.certified h (T.congruence s)

variable {b : Bundle} (i : base (Native.Quotient.laws p) ⊆ b) (j : Certified b)
  (h : Action.Classifies (T.relation s) p)
include i j h

theorem fold (a : Spells s t x) (ok : T.eq x x) :
    Proves b (.eq (emit p t) (Action.code p t)) := by
  induction a with
  | quoted => exact .refl _
  | app l r left right =>
    rw [emit_app _ l]
    have o := T.parts ok
    exact .trans (.ap (left o.1) (right o.2)) (Native.Quotient.app_derived i j h
      ((T.relation_iff l l).mpr o.1) ((T.relation_iff r r).mpr o.2)
      ((T.relation_iff (.app l r) (.app l r)).mpr ok))

/-- The domain is the canonical, well-typed expressions, and the two
choices of quotation boundary are independent. -/
theorem faithful (a : Spells s t x) (d : Spells s u y) (ox : T.eq x x) (oy : T.eq y y) :
    (Proves b (.eq (emit p t) (emit p u)) ↔ T.eq x y) ∧
    (value (emit p t) = value (emit p u) ↔ T.eq x y) ∧
    (value (emit p t) ≤ value (emit p u) ↔ T.eq x y) := by
  have l := fold i j h a ox
  have r := fold i j h d oy
  have up : T.eq x y → Proves b (.eq (emit p t) (emit p u)) := fun k =>
    .trans l (.trans (Native.Quotient.identify_derived i j h ((T.relation_iff a d).mpr k)) (.symm r))
  have mid : Proves b (.eq (emit p t) (emit p u)) → value (emit p t) = value (emit p u) :=
    fun k => k.sound j
  have down : value (emit p t) ≤ value (emit p u) → T.eq x y := by
    intro k
    have left : value (emit p t) = value (Action.code p t) := l.sound j
    have right : value (emit p u) = value (Action.code p u) := r.sound j
    rw [left,right,value,value,Observation.Completion.embed_le_iff] at k
    exact (T.relation_iff a d).mp
      ((h.order (T.congruence s) ((T.relation_iff a a).mpr ox)).mp k)
  exact ⟨⟨fun k => down (mid k).le,up⟩,⟨fun k => down k.le,fun k => mid (up k)⟩,
    ⟨down,fun k => (mid (up k)).le⟩⟩

/-- A single positive test answers source equality across all choices
of quotation boundary. Neither argument needs to be decoded at the host. -/
theorem probe (a : Spells s t x) (d : Spells s u y) (ox : T.eq x x) (oy : T.eq y y) :
    Proves b (.nle (Action.compare ▹ emit p t ▹ emit p u) .bottom) ↔ T.eq x y := by
  have l := fold i j h a ox
  have r := fold i j h d oy
  have m := Proves.ap (Proves.ap (.refl Action.compare) l) r
  have k := (h.test (T.congruence s) (fun _ z => i (Native.Quotient.contains p z)) j
    (y := u) ((T.relation_iff a a).mpr ox)).trans (T.relation_iff a d)
  exact ⟨fun e => k.mp (.nle e m (.refl _)),
    fun e => .nle (k.mpr e) (.symm m) (.refl _)⟩

/-- For any competing representation that can answer equality to each
reference by a convergence test, even a semantic inclusion already gives
a derivable equality in this translation. One reference suffices per pair.
The competing theory may be different. -/
theorem maximal (a : Spells s t x) (d : Spells s u y) (ox : T.eq x x) (oy : T.eq y y)
    {c : Bundle} (core : Head.rules ⊆ c) (cert : Certified c)
    (q : Lean.Expr → Term) (test : Term)
    (correct : ∀ z, T.eq z z → (Proves c (.nle (test ▹ q z) .bottom) ↔ T.eq x z))
    (inc : value (q x) ≤ value (q y)) :
    Proves b (.eq (emit p t) (emit p u)) := by
  apply (faithful i j h a d ox oy).1.mpr
  apply (correct y oy).mp
  have l := (correct x ox).mpr ox
  rw [Head.exact core cert,app_value] at l ⊢
  have bound := (Observation.Completion.embed_le_iff ..).mp inc
  intro missing
  exact l (le_bot_iff.mp ((Observation.Behavior.app_mono le_rfl bound).trans missing.le))


omit i j h in
theorem realize (eff : T.Enumerable s) :
    ∃ p : Term, Certified (base (Native.Quotient.laws p)) ∧
      ∀ {x y : Lean.Expr} {t u : QuotedTree} {f g : Lean.Expr → Bool},
        cut s f x = some t → cut s g y = some u →
        T.eq (canonical x) (canonical x) → T.eq (canonical y) (canonical y) →
        (Proves (base (Native.Quotient.laws p)) (.eq (emit p t) (emit p u)) ↔
          T.eq (canonical x) (canonical y)) ∧
        (value (emit p t) = value (emit p u) ↔ T.eq (canonical x) (canonical y)) ∧
        (value (emit p t) ≤ value (emit p u) ↔ T.eq (canonical x) (canonical y)) := by
  obtain ⟨p,k⟩ := Action.classify eff
  exact ⟨p,certified k,fun {_ _ _ _ f g} a d =>
    faithful (List.Subset.refl _) (certified k) k (cut_spells f a) (cut_spells g d)⟩

end Theory
end Hstar.KernelRun.LeanEquality
