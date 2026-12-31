module

public import Hstar.KernelRun.Firing

/-! # Equational reasoning and transport for signed claims -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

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
