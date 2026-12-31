module

public import Hstar.KernelRun.Reflection
public import Hstar.KernelQuote.Replay
import Hstar.KernelQuote.Frontier

/-! # Checking a parametric shortcut for conservative installation -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app
open KernelQuote
/-! ## One formal-parameter proof covers every substitution and every future theory -/

namespace Native

def parameters (n : Nat) := pack n param

theorem read_open (σ : Nat → Term) (e : Open) {n : Nat} (h : size e ≤ n) :
    read σ (Reg.get (parameters n) (lower e)) = e.eval σ := by
  induction e with
  | var i => rw [lower,parameters,slot_pack param h,read_param]; rfl
  | const => exact read_code ..
  | app f x i j =>
    obtain ⟨u,v⟩ := max_le_iff.mp h
    simp only [lower,Reg.get,read,KernelQuote.Transport.readTerm,i u,j v,Expr.eval]

theorem Atom.open_spec (σ : Nat → Term) (a : Atom) {n : Nat} (h : a.width ≤ n) :
    a.eval (assignment σ (parameters n)) = a.eval σ := by
  have e (x : Open) (k : size x ≤ n) :
      x.eval (assignment σ (parameters n)) = x.eval σ :=
    (read_lower ..).symm.trans (read_open σ x k)
  cases a with
  | eq x y | le x y | nle x y =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    simp only [eval,e x i,e y j]
  | yes k x | no k x =>
    simp only [eval,e x h]

theorem Item.open_spec (s : Bundle) (σ : Nat → Term) (r : Item) {n : Nat} (h : r.width ≤ n) :
    GoodAt s σ (Reg.get (parameters n) r.reg) ↔ r.reads s σ := by
  rw [meaning]
  cases r with
  | need a => rw [reads,reads,a.open_spec σ h]
  | unlessSame p a =>
    obtain ⟨i,j⟩ := max_le_iff.mp h
    rw [reads,reads,p.open_spec σ i,a.open_spec σ j]

namespace Plan

def count (q : Plan) := max q.output.width (width q.inputs)

def target (q : Plan) := Reg.get (parameters q.count) q.rule.output

def hypothesis (n : Nat) (r : Item) : Clause :=
  ⟨[],.lit (Reg.get (parameters n) r.reg)⟩

def context (l : List Law) (q : Plan) : Theory :=
  compile l ++ q.inputs.map (hypothesis q.count)

def test (l : List Law) (q : Plan) := Claim.nle
  (ExprQuotient.matchTerm q.target ▹ db (q.context l)) .bottom

variable {l : List Law} {q : Plan}

theorem instantiate {s : Bundle} (i : base l ⊆ s)
    (d : Derives (q.context l) q.target) : q.sound s := by
  intro σ a
  have sound_at : ∀ c ∈ q.context l, Respects s c ∨
      (∀ t, GoodAt s σ (Reg.get t c.output)) := by
    intro c m
    rcases List.mem_append.mp m with m|m
    · left
      rcases List.mem_append.mp m with m|m
      · exact (List.mem_append.mp m).elim (exceptions_ok _) (Structural.ok _)
      obtain ⟨r,k,j⟩ := List.mem_flatMap.mp m
      exact Law.respects (c := r) (i (List.mem_map_of_mem k)) j
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
    exact Or.inr fun _ => (r.open_spec s σ
      (le_trans (width_mem k) (le_max_right ..))).mpr (a r k)
  have h {t} (e : Derives (q.context l) t) : GoodAt s σ t := by
    induction e with
    | fire m x _ ih => exact (sound_at _ m).elim (fun b => b σ x ih) (fun b => b x)
  have z := (ask_good s σ (parameters q.count) q.output).mp (h d)
  rwa [q.output.open_spec σ (n := q.count) (le_max_left ..)] at z

theorem checked {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b) (l : List Law) (q : Plan) :
    Proves b (q.test l) ↔ Derives (q.context l) q.target :=
  Horn.reflect i j _ _

end Plan
end Native

/-! ## Conservative installation from finitely many successful program tests -/

namespace Native

namespace Law

def plans (c : Law) := c.forward :: (c.inputs.filter c.reverseAt).map c.reverse

def CertifiedBy (c : Law) (l : List Law) :=
  ∀ p ∈ c.plans, Derives (p.context l) p.target

variable {l : List Law} {c : Law}

theorem CertifiedBy.eliminate (h : c.CertifiedBy l) (σ : Nat → Term)
    {xs : List Claim} {y : Claim} (d : Signed.Direction (c.family σ) xs y) :
    Signed.Local (base l) xs y := by
  let t := base l ++ xs.map assume
  have sub : base l ⊆ t := fun _ m => List.mem_append_left _ m
  have use_plan : ∀ p ∈ c.plans, p.sound t := fun p m =>
    Plan.instantiate sub (h p m)
  cases d with
  | forward =>
    refine use_plan c.forward (.head _) σ ?_
    intro r m
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
    exact Signed.given _ (List.mem_map_of_mem j)
  | reverse j k u =>
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp u
    obtain ⟨a,rfl⟩ := p.inverse σ j
    obtain ⟨b,rfl⟩ := c.output.inverse σ k
    have e : p ∈ c.inputs.filter c.reverseAt :=
      List.mem_filter.mpr ⟨m,by simp [reverseAt,a,b]⟩
    refine use_plan (c.reverse p) (.tail _ (List.mem_map_of_mem e)) σ ?_
    intro r n
    rcases List.mem_cons.mp n with rfl|n
    · exact Signed.given _ (.head _)
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp n
    by_cases f : x.eval σ = p.eval σ
    · exact Or.inl f
    exact Or.inr (Signed.given _ (.tail _ (List.mem_filter.mpr
      ⟨List.mem_map_of_mem i,bne_iff_ne.mpr f⟩)))

theorem CertifiedBy.conservative (h : c.CertifiedBy l) :
    Signed.Conservative (base l) [c.family] := by
  apply Signed.iff_local.mpr
  intro r m σ xs y d
  cases List.mem_singleton.mp m
  exact h.eliminate σ d

theorem accelerate {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (h : ∀ p ∈ c.plans, Proves b (p.test l)) :
    Signed.Conservative (base l) [c.family] :=
  CertifiedBy.conservative fun p m => (Plan.checked i j l p).mp (h p m)

theorem safe {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (k : Certified (base l)) (h : ∀ p ∈ c.plans, Proves b (p.test l)) :
    Certified [c.family] :=
  (accelerate i j h).certified k

end Law
end Native

/-! ## Practical checking of a finite proof per orientation -/

namespace Native

/-- A proof certificate is a stream of rule numbers and simultaneous assignments. -/
def trace (steps : List (Nat × List QuotedTree)) (tail : QuotedTree := .leaf) : QuotedTree :=
  steps.foldr (fun (i,l) w => push i (l.foldr .node .leaf) w) tail

def Plan.valid (l : List Law) (p : Plan) (w : QuotedTree) :=
  verify (p.context l) [p.target] w

theorem Plan.valid_iff {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (l : List Law) (p : Plan) (w : QuotedTree) :
    p.valid l w = true ↔ Proves b (.nle
      ((checker (p.context l)).check ▹ Term.quoteTree p.target ▹ Term.quoteTree w) .bottom) :=
  (Horn.checked ..).trans ((checker _).verify i j p.target w).symm

def validate (l : List Law) : List Plan → List QuotedTree → Bool
  | [], [] => true
  | p :: ps, w :: ws => p.valid l w && validate l ps ws
  | _, _ => false

theorem validate_iff (l : List Law) (ps : List Plan) :
    (∃ ws, validate l ps ws = true) ↔
    ∀ p ∈ ps, Derives (p.context l) p.target := by
  induction ps with
  | nil => exact iff_of_true ⟨[],rfl⟩ (fun _ h => nomatch h)
  | cons p ps ih =>
    constructor
    · rintro ⟨_ | ⟨w,ws⟩,h⟩
      · contradiction
      rw [validate,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact (complete ..).mp ⟨w,(Horn.checked ..).mp h.1⟩
      exact ih.mp ⟨ws,h.2⟩ q m
    intro h
    obtain ⟨w,u⟩ := (complete ..).mpr (h p (.head _))
    obtain ⟨ws,v⟩ := ih.mpr fun q m => h q (.tail _ m)
    exact ⟨w :: ws,Bool.and_eq_true _ _ |>.mpr ⟨(Horn.checked ..).mpr u,v⟩⟩

theorem admit_rule {l : List Law} {c : Law} {ws : List QuotedTree}
    (h : validate l c.plans ws = true) : Signed.Conservative (base l) [c.family] :=
  Law.CertifiedBy.conservative ((validate_iff l c.plans).mp ⟨ws,h⟩)

/-- The exact same check can be delegated to the nine rules. -/
theorem program_iff {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
    (l : List Law) (c : Law) :
    (∃ ws, validate l c.plans ws = true) ↔ ∀ p ∈ c.plans, Proves b (p.test l) := by
  rw [validate_iff]
  simp only [Plan.checked i j]

end Native

/-! ## Open equations and negative order proved by the compiled checker -/

namespace Native

namespace Examples

local notation "X" => Expr.var (0 : Nat)
local notation "Y" => Expr.var (1 : Nat)
local notation "Z" => Expr.var (2 : Nat)
local infixl:70 " ⋆ " => Expr.app

def identity : Law := ⟨[],.eq (.const .identity ⋆ X) X⟩

def identityProof : QuotedTree :=
  let x := param 0
  let k := code .k
  let a := applyCode k x
  trace [(4,[applyCode (code .identity) x,applyCode a a,x]), (20,[k,k,x]), (21,[x,a])]

theorem identity_verified : validate head identity.plans [identityProof] = true := by decide

theorem identity_safe : Signed.Conservative KernelQuote.Head.rules [identity.family] :=
  admit_rule identity_verified

/-- Pointwise failure at one argument separates two functions. -/
def separate : Law := ⟨[.nle (X ⋆ Z) (Y ⋆ Z)],.nle X Y⟩

def both : List QuotedTree :=
  let a := param 0
  let b := param 1
  let z := param 2
  let p := binary 1 a b
  [push 23 (.node a (.node b (.node z .leaf))) (push 32 .leaf (push 0 p .leaf)),
   trace [(22,[a,b,z]),(32,[])]]

theorem separate_verified : validate head separate.plans both = true := by decide

theorem separate_safe : Signed.Conservative KernelQuote.Head.rules [separate.family] :=
  admit_rule separate_verified

theorem incomplete_rejected : validate head separate.plans (both.take 1) = false := by decide

theorem incorrect_rejected : validate head identity.plans [.leaf] = false := by decide

end Examples

/-! ## Conservative direct comparison of nameless programs -/

/-- Return a ground equation or a negative order fact for two checked programs.
A failed readback makes no claim. -/
def compareLive (sig : Signature) (n : Nat) (p q : Program) : Option Claim := do
  let _ ← sig.decode n p
  let _ ← sig.decode n q
  return if p = q then .eq p.close q.close else .nle p.close q.close

theorem compareLive_safe {sig : Signature} {n : Nat} {p q : Program} {c : Claim}
    (h : compareLive sig n p q = some c) :
    Signed.Conservative Head.rules [assume c] := by
  apply install (List.Subset.refl _) Head.certified (l := head)
  apply (checks_itself _).mpr
  simp only [compareLive, Bind.bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x,i,y,j,rfl⟩ := h
  split
  next e => subst q; exact .refl _
  next e =>
    have a := Signature.canonical i
    have b := Signature.canonical j
    exact (separate_live a b (mt (exact_erasure a b).mpr e)).negative (Head.basic (List.Subset.refl _))

end Native

end Hstar.KernelRun
