module

public import Hstar.KernelRun.Reflection

/-! # The nine computation rules check themselves and the annihilator foundation -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

open KernelQuote Observation.Completion.Reflection
local notation "X" => Expr.var (0 : Nat)
local notation "Y" => Expr.var (1 : Nat)
local notation "Z" => Expr.var (2 : Nat)
local notation "TOP" => Expr.const Term.top
local notation "BOT" => Expr.const Term.bottom
local notation "J" => Expr.const Term.j
local notation "K" => Expr.const Term.k
local notation "S" => Expr.const Term.s
local infixl:70 " ⋆ " => Expr.app

def head : List Law :=
  [⟨[],.eq (S ⋆ X ⋆ Y ⋆ Z) (X ⋆ Z ⋆ (Y ⋆ Z))⟩,
   ⟨[],.eq (K ⋆ X ⋆ Y) X⟩,
   ⟨[.le X Y],.le (X ⋆ Z) (Y ⋆ Z)⟩,
   ⟨[],.nle TOP BOT⟩,
   ⟨[],.eq (TOP ⋆ X) TOP⟩,
   ⟨[],.eq (BOT ⋆ X) BOT⟩,
   ⟨[],.le X (J ⋆ X ⋆ Y)⟩,
   ⟨[],.le Y (J ⋆ X ⋆ Y)⟩,
   ⟨[.le X Y,.nle X BOT],.nle Y BOT⟩]

theorem head_eq : base head = Head.rules := rfl

theorem checks_itself (p : Claim) :
    Proves Head.rules (lookup head p) ↔ Proves Head.rules p :=
  reflect (List.Subset.refl _) Head.certified head p

def pattern : Mixed.Pattern → Atom
  | .eq x y => .eq x y
  | .fact _ x => .yes .proof x

def mixed (c : Mixed.Rule) : Law := ⟨c.inputs.map pattern,pattern c.output⟩

theorem pattern_eq (x : Mixed.Pattern) (σ : Nat → Term) :
    (pattern x).eval σ = inject (Mixed.instanceAt σ x) := by cases x <;> rfl

theorem mixed_eq (x : Mixed.Rule) : (mixed x).family = raw x := by
  funext σ
  simp only [Law.family,mixed,raw,List.map_map,Function.comp_def,pattern_eq]

def arithmetic (b : Bool) := head ++ (FoldPair.vanish b).map mixed

theorem arithmetic_eq (b : Bool) : base (arithmetic b) = Head.rules ++ core b := by
  simp only [arithmetic,base,List.map_append,List.map_map,Function.comp_def,mixed_eq,core]
  rfl

theorem checks_arithmetic (b : Bool) (p : Claim) :
    Proves (Head.rules ++ core b) (lookup (arithmetic b) p) ↔
    Proves (Head.rules ++ core b) p := by
  have i : Head.rules ⊆ Head.rules ++ core b := fun _ h => List.mem_append_left _ h
  rw [reflect i (Head.certified.append (core_certified b)),arithmetic_eq]

end Native

end Hstar.KernelRun
