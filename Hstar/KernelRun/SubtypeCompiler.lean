module

public import Hstar.KernelRun.Membership
public import Hstar.KernelRun.LeanEquality

/-! # Short programs for Boolean subtypes with checked refutations

The compiler works with a finite supply of candidate proofs. It asks
the kernel to check a single equation covering the original function
and both branches of its proposed table. Missing refutations leave
the corresponding outputs in the table.
-/

@[expose] public section
namespace Hstar.KernelRun.SubtypeCompiler

open KernelQuote Domain
open Observation.Completion.Reflection.Work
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
