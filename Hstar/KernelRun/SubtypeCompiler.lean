module

public import Hstar.KernelRun.Membership
public import Hstar.KernelRun.GuardedEquality
public import Hstar.KernelRun.LeanEquality
import Hstar.KernelQuote.Frontier
import Hstar.Oracle.ComplementMask

/-! # Compiling subtype functions with incomplete evidence

The compiler works with a finite supply of candidate proofs. It asks
the kernel to check a single equation covering the original function
and both branches of its proposed table. Missing refutations leave
the corresponding outputs in the table. For a block of arguments
sharing one condition, a single mask preserves the distinction
between unresolved evidence and proved membership.
-/

@[expose] public section
namespace Hstar.KernelRun.SubtypeCompiler

open KernelQuote Domain
open Observation.Completion.Reflection.Work hiding embed
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "I" => Term.identity

/-- Compile by behavior. The constant and identity cases need no table. -/
def unary (f : Bool → Bool) : Hstar.Term :=
  if f true = f false then K ▹ Cases.bool.lit (f true)
  else if f true then I else Cases.bool.arrow (fun _ => Cases.bool.lit) f

theorem computes (f : Bool → Bool) :
    Cases.bool.Computes (fun _ => Cases.bool) f (unary f) := by
  intro x
  unfold unary
  split
  · rename_i h
    have e : f true = f x := by
      cases x
      · exact h
      rfl
    rw [e]
    exact .single (.k ..)
  split
  · rename_i h k
    have e : f x = x := by
      cases x
      · cases a : f false
        · rfl
        exact (h (k.trans a.symm)).elim
      exact k
    rw [e]
    exact identity_apply _
  exact Cases.bool.apply (fun _ => Cases.bool.lit) f x

/-- Fill an excluded branch with the other answer to expose constant
functions. With two excluded branches use one fixed representative. -/
def fill (excluded f : Bool → Bool) (b : Bool) : Bool :=
  if excluded b then if excluded (!b) then false else f (!b) else f b

def emit (excluded f : Bool → Bool) := unary (fill excluded f)

theorem run (e f : Bool → Bool) (b : Bool) (h : e b = false) :
    Reduces (emit e f ▹ Cases.bool.lit b) (Cases.bool.lit (f b)) := by
  have k := computes (fill e f) b
  rw [show fill e f b = f b by simp [fill,h]] at k
  exact k

theorem fill_eq (e f g : Bool → Bool) :
    fill e f = fill e g ↔ Agrees (fun x => e x) f g := by
  constructor
  · intro h x d
    cases k : e x
    · exact (d (by simpa [fill,k] using congrFun h x)).elim
    rfl
  intro h
  have same (x : Bool) (k : e x = false) : f x = g x :=
    Decidable.byContradiction fun a => Bool.false_ne_true (k.symm.trans (h x a))
  funext x
  cases a : e x <;> cases b : e (!x) <;> simp [fill,a,b,same]

/-- At fixed evidence, syntax alone achieves every permitted merge.
Proof equality in any sound extension has exactly the same kernel. -/
theorem exact {s : Bundle} (i : Spine.rules ⊆ s) (j : Certified s)
    (e f g : Bool → Bool) :
    (emit e f = emit e g ↔ Agrees (fun x => e x) f g) ∧
    (Proves s (.eq (emit e f) (emit e g)) ↔ Agrees (fun x => e x) f g) := by
  have a := fun (h : Agrees (fun x => e x) f g) => congrArg unary ((fill_eq e f g).mpr h)
  have b : Proves s (.eq (emit e f) (emit e g)) → Agrees (fun x => e x) f g := by
    intro h x d
    cases k : e x
    · have call := Proves.ap h (.refl (Cases.bool.lit x))
      have v := Proves.trans (.symm (Spine.reduce i (run e f x k)))
        (.trans call (Spine.reduce i (run e g x k)))
      exact (((Cases.bool.signed i j _ _).mpr d).sound j (Eq.le (v.sound j))).elim
    rfl
  have same : emit e f = emit e g → Proves s (.eq (emit e f) (emit e g)) :=
    fun k => k ▸ .refl _
  exact ⟨⟨b ∘ same,a⟩,⟨b,same ∘ a⟩⟩

/-! ## Reusing results when the supply of refutations grows -/

def freeze (x : Bool) := Term.k.comp (.c ▹ I ▹ Cases.bool.lit x)

/-- Reapply this program to the old payload. Never identify the old
and new programs globally. -/
def update (e : Bool → Bool) : Term :=
  if e true then
    if e false then K ▹ (K ▹ Cases.bool.lit false) else freeze false
  else if e false then freeze true else I

theorem update_run {e d : Bool → Bool} (grows : ∀ b, e b → d b) (f : Bool → Bool) :
    Reduces (update d ▹ emit e f) (emit d f) := by
  have atBit (x : Bool) (h : d x = false) :
      Reduces (freeze x ▹ emit e f) (K ▹ Cases.bool.lit (f x)) := by
    have a : e x = false := Bool.eq_false_iff.mpr fun k => Bool.false_ne_true (h.symm.trans (grows x k))
    refine (Hstar.b_apply ..).trans (Reduces.app_right _ ?_)
    exact (Hstar.c_apply ..).trans (((identity_apply _).app_left _).trans (run e f x a))
  cases a : d true <;> cases b : d false
  · have same : e = d := by
      funext x
      have h : d x = false := by cases x <;> assumption
      rw [h]
      exact Bool.eq_false_iff.mpr fun k => Bool.false_ne_true (h.symm.trans (grows x k))
    rw [same]
    simpa [update,a,b] using identity_apply (emit d f)
  · have k : emit d f = K ▹ Cases.bool.lit (f true) := by simp [emit,unary,fill,a,b]
    simpa [update,a,b,k] using atBit true a
  · have k : emit d f = K ▹ Cases.bool.lit (f false) := by simp [emit,unary,fill,a,b]
    simpa [update,a,b,k] using atBit false b
  have k : emit d f = K ▹ Cases.bool.lit false := by simp [emit,unary,fill,a,b]
  simp only [update,a,b,ite_true,k]
  exact .single (.k ..)

/-! ## Checked extraction from expressions -/

def bits (t f b : Bool) := if b then t else f

def Represents (P : Bool → Prop) (g : Subtype P → Bool) (t f : Bool) :=
  g = onSubtype P (bits t f)

theorem branches (P : Bool → Prop) (g : Subtype P → Bool) (t f : Bool)
    (left : ∀ a : P true, g ⟨true,a⟩ = t) (right : ∀ a : P false, g ⟨false,a⟩ = f) :
    Represents P g t f := by
  funext x
  rcases x with ⟨_|_,a⟩
  · exact right a
  exact left a

theorem impossible (P : Bool → Prop) (g : Subtype P → Bool) (x y : Bool) (h : ¬ P x) :
    ∀ a : P x, g ⟨x,a⟩ = y := fun a => (h a).elim

theorem correct {P : Bool → Prop} {g : Subtype P → Bool} {t f : Bool}
    (h : Represents P g t f) (x : Subtype P) :
    Reduces (unary (bits t f) ▹ Cases.bool.lit x.val) (Cases.bool.lit (g x)) := by
  rw [show g = _ from h]
  exact computes (bits t f) x.val

/-! ## A shared condition on a block of a finite dependent table -/

namespace Optional

open GuardedEquality JointSearch
open GuardedEquality.Mask (key spec)
open Observation (Behavior)
open Observation.Completion.DataTerms (value value_app)
local notation "BOT" => Term.bottom
local notation "val" => (Algebra.denote (D := Behavior))

variable {α : Type} (A : Cases α) (opt : α → Bool)

/-- Use the masked function at the optional coordinates only. -/
def combine (u v : Term) := A.tab fun x => (if opt x then v else u) ▹ A.lit x

def wrap (z u : Term) := combine A opt u (Mask.fill z (A.restrict ▹ u))

/-- One closed restriction acts on any implementation of the table. -/
def restrict (z : Term) :=
  let f := Expr.var (α := Option Empty) none
  let payload := Expr.app (.const (.j ▹ (.div ▹ z))) (.app (.const A.restrict) f)
  let row := fun x => Expr.app (if opt x then payload else f) (.const (A.lit x))
  (Polynomial.substExpr row A.tree).abstractOptimized.close

theorem run (z u : Term) : Reduces (restrict A opt z ▹ u) (wrap A opt z u) := by
  unfold restrict Expr.close
  refine (Nameless.beta_step ..).trans ?_
  rw [Cases.plug]
  exact A.map Reduces (fun _ => .refl) (fun h e => Reduces.app h e) fun x => by
    cases opt x <;> exact .refl

/-- Keep the compulsory answers fixed and expose the whole optional
block as one argument of an ordinary program. -/
def context (u : Term) :=
  let row := fun x => Expr.app (if opt x then Expr.var (α := Option Empty) none else .const u)
    (.const (A.lit x))
  (Polynomial.substExpr row A.tree).abstractOptimized.close

theorem context_run (u v : Term) :
    Reduces (context A opt u ▹ v) (combine A opt u v) := by
  unfold context Expr.close
  refine (Nameless.beta_step ..).trans ?_
  rw [Cases.plug]
  exact A.map Reduces (fun _ => .refl) (fun h e => Reduces.app h e) fun x => by
    cases opt x <;> exact .refl

variable {l : List Native.Law} {p n : Claim}
variable (i : Native.base JointSearch.laws ⊆ Native.base l) (j : Certified (Native.base l))
  (safe : Proves (Native.base l) p → ¬ Proves (Native.base l) n)
local notation "Der" => Proves (Native.base l)
attribute [local irreducible] key
local notation "z₀" => key l p n

variable {β : α → Type} (B : ∀ x, Cases (β x))
  {f g : ∀ x, β x} {u v : Term} (hu : A.Computes B f u) (hv : A.Computes B g v)

private theorem row (z u : Term) (x : α) :
    Reduces (wrap A opt z u ▹ A.lit x)
      ((if opt x then Mask.fill z (A.restrict ▹ u) else u) ▹ A.lit x) :=
  A.run _ _

include i j safe hu

theorem admitted (x : α) (m : opt x → Der p) :
    Der (.eq (wrap A opt z₀ u ▹ A.lit x) ((B x).lit (f x))) := by
  have b := Head.basic (Exclusion.head (core i))
  refine .trans (Spine.reduce b (row ..)) ?_
  split
  · next h =>
    exact .trans (.ap (reset i ((spec i j safe).1 (m h)) _) (.refl _))
      (Spine.reduce b ((A.restrict_apply u x).trans (hu x)))
  exact Spine.reduce b (hu x)

omit hu in
theorem excluded (x : α) (h : opt x) (neg : Der n) (w : Term) :
    Der (.eq (wrap A opt z₀ w ▹ A.lit x) .top) := by
  have hd := Exclusion.head (core i)
  refine .trans (Spine.reduce (Head.basic hd) (row ..)) ?_
  rw [ite_eq_left h]
  have t := Exclusion.excluded (core i) j _ (A.restrict ▹ w) ((spec i j safe).2.1.mpr neg)
  exact .trans (.ap t (.refl _)) (Head.top hd _)

open Observation.Completion in
private theorem read (x : α) (m : opt x → ¬ Der n) :
    value (wrap A opt z₀ u ▹ A.lit x) = value ((B x).lit (f x)) := by
  have b := Head.basic (Exclusion.head (core i))
  refine Eq.trans ((Spine.reduce b (row ..)).sound j) ?_
  split
  · next h =>
    have e : val z₀ = ⊥ := by_contra fun k => m h ((spec i j safe).2.1.mp k)
    have k : value (Mask.fill z₀ (A.restrict ▹ u)) = value (A.restrict ▹ u) := by
      change value (Term.join (.div ▹ z₀) _) = _
      rw [join_value,value_app,Reflection.Merge.value_div,show value z₀ = embed (⊥ : Behavior) by
        exact congrArg embed e, Reflection.Complement.div_zero,sup_eq_right.mpr (embed_bot_le _)]
    rw [value_app,k,← value_app]
    exact (Spine.reduce b ((A.restrict_apply u x).trans (hu x))).sound j
  exact (Spine.reduce b (hu x)).sound j

open Development (spine)

omit i j safe hu in
private theorem feed (t : Term) (xs : List Term) :
    Reduces ((Cases.feed (.const I) xs).eval id ▹ t) (spine t xs) := by
  refine (Cases.feed_run _ t _ _).trans ?_
  rw [List.map_id]
  exact Development.spine_le (identity_apply _) _

omit j safe hu in
private theorem top (xs : List Term) : Der (.eq (spine .top xs) .top) := by
  have run (t : Term) (e : Der (.eq t .top)) : Der (.eq (spine t xs) .top) := by
    induction xs generalizing t with
    | nil => exact e
    | cons x xs ih =>
      exact ih _ (.trans (.ap e (.refl _)) (Head.top (Exclusion.head (core i)) _))
  exact run _ (.refl _)

/-- Any call returning the original literal needs membership when
the type contains another distinguishable value. -/
theorem calls (x : α) [Nontrivial (β x)] :
    Der (.eq (wrap A opt z₀ u ▹ A.lit x) ((B x).lit (f x))) ↔ (opt x → Der p) := by
  refine ⟨fun k a => ?_,admitted A opt i j safe B hu x⟩
  have basic := Head.basic (Exclusion.head (core i))
  obtain ⟨y,d⟩ := exists_ne (f x)
  obtain ⟨xs,r,_⟩ := (B x).apart d.symm BOT .top
  let c := (Cases.feed (.const I) (A.lit x :: xs)).eval id
  have live : Der (.nle (c ▹ .top) BOT) := by
    have h := (Spine.reduce basic (feed .top (A.lit x :: xs))).trans (top i _)
    have sep : Der (.nle .top BOT) :=
      .fire (c := Spine.separate) (basic (.tail _ (.tail _ (.tail _ (.head _)))))
        (fun _ => BOT) (fun _ b => nomatch b)
    exact .nle sep h.symm (.refl _)
  have e := (Spine.reduce basic (row A opt z₀ u x)).symm.trans k
  rw [ite_eq_left a] at e
  refine ((Mask.zero_iff i j safe (x := A.restrict ▹ u) live).mp ?_).1
  let t := Mask.fill z₀ (A.restrict ▹ u)
  have h := Proves.ap (.refl ((Cases.feed (.const I) xs).eval id)) e
  exact .trans (Spine.reduce basic (feed t (A.lit x :: xs)))
    (.trans (.symm (Spine.reduce basic (feed (t ▹ A.lit x) xs)))
      (.trans h (Spine.reduce basic ((feed _ _).trans r))))

include hv

omit j safe in
private theorem mandatory (agree : ∀ x, opt x = false → f x = g x) (t : Term) :
    Der (.eq (combine A opt u t) (combine A opt v t)) := by
  have b := Head.basic (Exclusion.head (core i))
  apply (A.tab_proved b _ _).mpr
  intro x
  cases h : opt x
  · have e := hu x
    rw [agree x h] at e
    exact .trans (Spine.reduce b e) (.symm (Spine.reduce b (hv x)))
  exact .refl _

/-- Compare all answers. A single exclusion proof covers any number of differences. -/
theorem equal :
    let a := wrap A opt z₀ u
    let b := wrap A opt z₀ v
    let same := ∀ x, f x ≠ g x → opt x ∧ Der n
    (Der (.eq a b) ↔ same) ∧ (value a = value b ↔ same) := by
  have basic := Head.basic (Exclusion.head (core i))
  have back (e : value (wrap A opt z₀ u) = value (wrap A opt z₀ v)) :
      ∀ x, f x ≠ g x → opt x ∧ Der n := by
    intro x d
    by_contra h
    have stay : opt x → ¬ Der n := fun a b => h ⟨a,b⟩
    apply d
    apply ((B x).order ..).mp
    refine Eq.le ?_
    rw [← read A opt i j safe B hu x stay,← read A opt i j safe B hv x stay,
      value_app,value_app,e]
  have go (same : ∀ x, f x ≠ g x → opt x ∧ Der n) :
      Der (.eq (wrap A opt z₀ u) (wrap A opt z₀ v)) := by
    have fixed : ∀ x, opt x = false → f x = g x :=
      fun x h => by_contra fun d => Bool.false_ne_true (h.symm.trans (same x d).1)
    have payload : Der (.eq (Mask.fill z₀ (A.restrict ▹ u)) (Mask.fill z₀ (A.restrict ▹ v))) := by
      by_cases e : Der n
      · have t := (spec i j safe).2.1.mpr e
        exact .trans (Exclusion.excluded (core i) j _ _ t)
          (.symm (Exclusion.excluded (core i) j _ _ t))
      apply Proves.ap (.refl _)
      apply (A.restrict_proved basic _ _).mpr
      intro x
      have h := hu x
      rw [show f x = g x from by_contra fun d => e (same x d).2] at h
      exact .trans (Spine.reduce basic h) (.symm (Spine.reduce basic (hv x)))
    refine .trans (mandatory A opt i B hu hv fixed _) ?_
    apply (A.tab_proved basic _ _).mpr
    intro x
    split
    · exact .ap payload (.refl _)
    exact .refl _
  exact ⟨⟨fun h => back (h.sound j),go⟩,⟨back,fun h => (go h).sound j⟩⟩

/-- With the old programs fixed, a sound extension cannot discover
a new equality between them. Recompile if the extension proves a new
exclusion relevant to this comparison. -/
theorem stable {s : Bundle} (inc : Native.base l ⊆ s) (ok : Certified s) :
    let a := wrap A opt z₀ u
    let b := wrap A opt z₀ v
    Proves s (.eq a b) ↔ Der (.eq a b) := by
  have h := equal A opt i j safe B hu hv
  exact ⟨fun d => h.1.mpr (h.2.mp (d.sound ok)), Signed.lift inc⟩

/-- Non-inclusion needs a distinguishing input and a proof of access.
The single context in the reverse implication can observe all optional
answers, including joint effects of more than one difference. -/
theorem signed :
    Der (.nle (wrap A opt z₀ u) (wrap A opt z₀ v)) ↔
      ∃ x, f x ≠ g x ∧ (opt x → Der p) := by
  have basic := Head.basic (Exclusion.head (core i))
  constructor
  · intro h
    by_contra no
    have fixed : ∀ x, opt x = false → f x = g x := fun x b =>
      by_contra fun d => no ⟨x,d,fun k => (Bool.false_ne_true (b.symm.trans k)).elim⟩
    have m := mandatory A opt i B hu hv fixed (Mask.fill z₀ (A.restrict ▹ v))
    have w := Proves.nle h (.symm (Spine.reduce basic (context_run A opt u _)))
      (m.symm.trans (.symm (Spine.reduce basic (context_run A opt u _))))
    have pos := ((Mask.contextual i j safe _ _ _).mp w).1
    apply h.sound j
    refine Eq.le ((equal A opt i j safe B hu hv).2.mpr ?_)
    exact fun x d => (no ⟨x,d,fun _ => pos⟩).elim
  rintro ⟨x,d,a⟩
  exact Spine.lift basic (z := A.lit x)
    (.nle (((B x).signed basic j _ _).mpr d)
      (.symm (admitted A opt i j safe B hu x a)) (.symm (admitted A opt i j safe B hv x a)))

end Optional

open Lean

/-- Check the claim and proof through the existing nameless quotation. -/
def checked (env : Lean.Kernel.Environment) (typ cert : Lean.Expr) : Bool := Id.run do
  let header : Lean.ConstantVal := ⟨`Wire.fresh,[],typ⟩
  let s := interface header [cert]
  let some goal := s.quote typ | return false
  let some proof := s.quote cert | return false
  return s.replay env 10000000 4096 goal proof

def bit? (x : Lean.Expr) : Option Bool :=
  if x.isConstOf ``Bool.true then some true
  else if x.isConstOf ``Bool.false then some false else none

/-- A proposal contains the source certificate separately from the payload. -/
structure Table where
  yes : Bool
  no : Bool
  proof : Lean.Expr

def Table.term (a : Table) := unary (bits a.yes a.no)

def Table.valid (a : Table) (env : Kernel.Environment) (p g : Lean.Expr) :=
  checked env (mkApp4 (mkConst ``Represents) p g (toExpr a.yes) (toExpr a.no)) a.proof

/-- A successful comparison supplies a proof at the original source type.
The kernel still checks the result before export. -/
def compare (env : Kernel.Environment) (g h : Lean.Expr) (a b : Table) : MetaM (Option Lean.Expr) := do
  unless a.term == b.term do return none
  let cert ← Meta.mkEqTrans a.proof (← Meta.mkEqSymm b.proof)
  return if checked env (← Meta.mkEq g h) cert then some cert else none

def member (p b h : Lean.Expr) :=
  mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Bool) p b h

def branch (p g : Lean.Expr) (x : Bool) : MetaM (Option Bool) :=
  Meta.withLocalDeclD `h (mkApp p (toExpr x)) fun h => do
    return bit? (← Meta.whnf (mkApp g (member p (toExpr x) h)))

def evidence (p g : Lean.Expr) (x y : Bool) (refutation : Option Lean.Expr) :
    MetaM Lean.Expr := do
  if let some h := refutation then
    return mkApp5 (mkConst ``impossible) p g (toExpr x) (toExpr y) h
  let eq ← Meta.mkEqRefl (toExpr y)
  return .lam .anonymous (mkApp p (toExpr x)) eq .default

/-- Unknown branches must compute a bit without inspecting the proof.
An excluded branch instead needs a proof of its negation. -/
def extract (p g : Lean.Expr) (deny : Bool → Option Lean.Expr) : MetaM (Option Table) := do
  if p.hasFVar || p.hasLooseBVars || p.hasMVar ||
      g.hasFVar || g.hasLooseBVars || g.hasMVar then return none
  let read := fun x => if (deny x).isSome then pure (some false) else branch p g x
  let some t ← read true | return none
  let some f ← read false | return none
  let answers := fill (fun x => (deny x).isSome) (bits t f)
  let l ← evidence p g true (answers true) (deny true)
  let r ← evidence p g false (answers false) (deny false)
  let a : Table := ⟨answers true,answers false,mkApp6 (mkConst ``branches)
    p g (toExpr (answers true)) (toExpr (answers false)) l r⟩
  return if a.valid (← getEnv).toKernelEnv p g then some a else none

/-- Preserve the original quotation for functions outside the fragment.
An unlinked open input can fail both paths. -/
def lower (s : Signature) (p g : Lean.Expr) (deny : Bool → Option Lean.Expr) :
    MetaM (Option (Sum QuotedTree Table)) := do
  if let some a ← extract p g deny then return some (.inr a)
  return (LeanEquality.cut s (fun _ => false) g).map .inl

end Hstar.KernelRun.SubtypeCompiler
