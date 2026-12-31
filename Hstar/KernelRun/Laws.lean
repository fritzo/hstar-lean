module

public import Hstar.KernelRun.Atoms

/-! # Forward, contrapositive and structural rules of the signed calculus -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app
/-! ## Compiling all orientations of one native law -/

namespace Native

structure Law where
  inputs : List Atom
  output : Atom
  deriving Repr

def Law.family (c : Law) : Family := fun σ => ⟨c.inputs.map (Atom.eval σ),c.output.eval σ⟩

structure Plan where
  inputs : List Item
  output : Atom
  deriving Repr

def Plan.rule (p : Plan) : Clause := ⟨p.inputs.map Item.reg,ask p.output.reg⟩

def Plan.sound (s : Bundle) (p : Plan) :=
  ∀ σ, (∀ r ∈ p.inputs, r.reads s σ) → Proves s (p.output.eval σ)

theorem Plan.respects {s : Bundle} {p : Plan} (h : p.sound s) : Respects s p.rule := by
  intro σ d k
  apply (ask_good ..).mpr
  exact h _ fun r m => (r.meaning s σ d).mp (k _ (List.mem_map_of_mem m))

def width : List Item → Nat
  | [] => 0
  | a :: l => max a.width (width l)

theorem width_mem {r : Item} {l : List Item} (h : r ∈ l) : r.width ≤ width l := by
  induction h with
  | head => exact le_max_left ..
  | tail _ _ i => exact le_trans i (le_max_right ..)

theorem Plan.apply {t : Theory} {p : Plan} (i : p.rule ∈ t) (σ : Nat → Term)
    (h : ∀ r ∈ p.inputs, Derives t (r.tree σ)) :
    Derives t (evidence (p.output.eval σ)) := by
  let n := max p.output.width (width p.inputs)
  rw [show evidence (p.output.eval σ) =
      Reg.get (pack n (code ∘ σ)) p.rule.output from
    (Item.put σ (.need p.output) (n := n) (le_max_left ..)).symm]
  apply Derives.fire i
  intro r m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  rw [a.put σ (le_trans (width_mem j) (le_max_right ..))]
  exact h a j

namespace Law

def forward (c : Law) : Plan := ⟨c.inputs.map Item.need,c.output⟩

def reverse (c : Law) (p : Atom) : Plan :=
  ⟨.need c.output.flip :: c.inputs.map (Item.unlessSame p),p.flip⟩

def reverseAt (c : Law) (p : Atom) : Bool := p.signed && c.output.signed

def clauses (c : Law) : Theory :=
  c.forward.rule :: (c.inputs.filter c.reverseAt).map fun p => (c.reverse p).rule

variable {s : Bundle} {c : Law}

theorem forward_ok (i : c.family ∈ s) : c.forward.sound s := by
  intro σ h
  refine .fire i σ ?_
  intro a m
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
  exact h (.need p) (List.mem_map_of_mem j)

theorem reverse_ok (i : c.family ∈ s) (p : Atom) (m : p ∈ c.inputs)
    (b : c.reverseAt p = true) : (c.reverse p).sound s := by
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp b
  intro σ h
  refine .contra i σ (p.flipped σ u) (c.output.flipped σ v)
    (List.mem_map_of_mem m) (h _ (.head _)) ?_
  intro a j e
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp j
  exact Or.resolve_left (h (.unlessSame p q) (.tail _ (List.mem_map_of_mem k))) e

theorem respects (i : c.family ∈ s) {a : Clause} (m : a ∈ c.clauses) : Respects s a := by
  rcases List.mem_cons.mp m with rfl|m
  · exact Plan.respects (forward_ok i)
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,b⟩ := List.mem_filter.mp j
  exact Plan.respects (reverse_ok i p k b)

end Law

end Native

/-! ## Replay of forward and contrapositive deductions on quoted claims -/

namespace Native

def Has (t : Theory) (p : Claim) := Derives t (evidence p)

variable {t : Theory} {c : Law}

theorem Law.apply (h : c.forward.rule ∈ t) (σ : Nat → Term)
    (i : ∀ p ∈ (c.family σ).inputs, Has t p) : Has t (c.family σ).output := by
  refine Plan.apply (p := c.forward) h σ ?_
  intro r m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  exact i _ (List.mem_map_of_mem j)

theorem Law.fire (h : c.clauses ⊆ t) (σ : Nat → Term)
    (i : ∀ p ∈ (c.family σ).inputs, Has t p) : Has t (c.family σ).output :=
  Law.apply (c := c) (h (.head _)) σ i

theorem Law.contra (b : exceptions ⊆ t) (h : c.clauses ⊆ t) (σ : Nat → Term)
    {p q u : Claim} (j : Opposite p q) (k : Opposite (c.family σ).output u)
    (m : p ∈ (c.family σ).inputs) (v : Has t u)
    (i : ∀ a ∈ (c.family σ).inputs, a ≠ p → Has t a) : Has t q := by
  obtain ⟨a,r,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,rfl⟩ := a.inverse σ j
  obtain ⟨n,rfl⟩ := c.output.inverse σ k
  have e : a ∈ c.inputs.filter c.reverseAt := List.mem_filter.mpr
    ⟨r,by simp [reverseAt,l,n]⟩
  refine Plan.apply (p := c.reverse a) (h (.tail _ (List.mem_map.mpr ⟨a,e,rfl⟩))) σ ?_
  intro x mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact v
  obtain ⟨z,y,rfl⟩ := List.mem_map.mp mem
  exact discharge b (i (z.eval σ) (List.mem_map_of_mem y))

theorem Law.invoke (h : c.forward.rule ∈ t) (σ : Nat → Term)
    (i : ∀ p ∈ c.inputs, Has t (p.eval σ)) : Has t (c.output.eval σ) := by
  apply Law.apply (c := c) h σ
  intro p m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  exact i a j

end Native

/-! ## Equational reasoning and transport for signed claims -/

namespace Native

namespace Structural

local notation "a" => Expr.var (0 : Nat)
local notation "b" => Expr.var (1 : Nat)
local notation "var2" => Expr.var (2 : Nat)
local notation "d" => Expr.var (3 : Nat)

def refl : Law := ⟨[],.eq a a⟩
def symm : Law := ⟨[.eq a b],.eq b a⟩
def trans : Law := ⟨[.eq a b,.eq b var2],.eq a var2⟩
def ap : Law := ⟨[.eq a b,.eq var2 d],.eq (.app a var2) (.app b d)⟩
def le : Law := ⟨[.le a b,.eq a var2,.eq b d],.le var2 d⟩
def nle : Law := ⟨[.nle a b,.eq a var2,.eq b d],.nle var2 d⟩
def yes (k : Tag) : Law := ⟨[.yes k a,.eq a b],.yes k b⟩
def no (k : Tag) : Law := ⟨[.no k a,.eq a b],.no k b⟩

def tags : List Tag := [.proof,.form,.valid,.strict,.closure,.unique]

def laws := [refl,symm,trans,ap,le,nle] ++ tags.map yes ++ tags.map no

def rules : Theory := laws.map fun p => p.forward.rule

theorem tags_complete (k : Tag) : k ∈ tags := by cases k <;> decide

theorem unary_yes (k : Tag) : yes k ∈ laws :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (tags_complete k)))

theorem unary_no (k : Tag) : no k ∈ laws :=
  List.mem_append_right _ (List.mem_map_of_mem (tags_complete k))

theorem sound (s : Bundle) {p : Law} (i : p ∈ laws) : p.forward.sound s := by
  intro σ h
  simp only [laws,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with (((rfl|rfl|rfl|rfl|rfl|rfl)|⟨k,_,rfl⟩)|⟨k,_,rfl⟩)
  · exact .refl _
  · exact Proves.symm (h _ (.head _))
  · exact Proves.trans (h _ (.head _)) (h _ (.tail _ (.head _)))
  · exact Proves.ap (h _ (.head _)) (h _ (.tail _ (.head _)))
  · exact Proves.le (h _ (.head _)) (h _ (.tail _ (.head _))) (h _ (.tail _ (.tail _ (.head _))))
  · exact Proves.nle (h _ (.head _)) (h _ (.tail _ (.head _))) (h _ (.tail _ (.tail _ (.head _))))
  · exact Proves.yes (h _ (.head _)) (h _ (.tail _ (.head _)))
  exact Proves.no (h _ (.head _)) (h _ (.tail _ (.head _)))

theorem ok (s : Bundle) {r : Clause} (h : r ∈ rules) : Respects s r := by
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp h
  exact Plan.respects (sound s i)

def env (x y z w : Term) : Nat → Term
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

theorem invoke {t : Theory} (i : rules ⊆ t) {p : Law} (m : p ∈ laws) (σ : Nat → Term)
    (h : ∀ r ∈ p.inputs, Has t (r.eval σ)) : Has t (p.output.eval σ) :=
  Law.invoke (c := p) (i (List.mem_map.mpr ⟨p,m,rfl⟩)) σ h

end Structural
end Native

end Hstar.KernelRun
