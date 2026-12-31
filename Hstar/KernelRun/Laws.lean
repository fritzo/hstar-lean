module

public import Hstar.KernelRun.Except

/-! # Compiling all orientations of one native law -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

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

end Hstar.KernelRun
