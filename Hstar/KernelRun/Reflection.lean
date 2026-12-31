module

public import Hstar.KernelRun.Laws
public import Hstar.Oracle.WorkConservation

/-! # Exact self-checking of signed deductions, including the arithmetic core -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
open KernelQuote Observation.Completion.Reflection
/-! ## Exact self-interpretation of all finitely presented signed Horn theories -/

namespace Native

def base (l : List Law) : Bundle := l.map Law.family

def compile (l : List Law) : Theory :=
  exceptions ++ Structural.rules ++ l.flatMap Law.clauses

variable {l : List Law} {p : Claim}

theorem contains_exception : exceptions ⊆ compile l :=
  fun _ m => List.mem_append_left _ (List.mem_append_left _ m)

theorem contains_structure : Structural.rules ⊆ compile l :=
  fun _ m => List.mem_append_left _ (List.mem_append_right _ m)

theorem contains {c : Law} (m : c ∈ l) : c.clauses ⊆ compile l :=
  fun _ i => List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,i⟩)

theorem respects {r : Clause} (i : r ∈ compile l) : Respects (base l) r := by
  rcases List.mem_append.mp i with a|a
  · exact (List.mem_append.mp a).elim (exceptions_ok _) (Structural.ok _)
  obtain ⟨c,m,k⟩ := List.mem_flatMap.mp a
  exact Law.respects (c := c) (List.mem_map_of_mem m) k

theorem generalize_proof {x : QuotedTree} (d : Derives (compile l) x) (σ : Nat → Term) :
    GoodAt (base l) σ x := by
  induction d with
  | fire m y _ h => exact respects m σ y h

theorem decode (h : Has (compile l) p) : Proves (base l) p := by
  have a := generalize_proof h (fun _ => .k)
  change Proves _ (parse _ (fact p)) at a
  rwa [parse_fact] at a

open Structural (env)

theorem encode (h : Proves (base l) p) : Has (compile l) p := by
  have i := contains_structure (l := l)
  induction h with
  | refl x =>
    exact Structural.invoke i (p := Structural.refl) (by simp [Structural.laws])
      (env x x x x) (fun _ m => nomatch m)
  | @symm x y _ h =>
    refine Structural.invoke i (p := Structural.symm) (by simp [Structural.laws]) (env x y x x) ?_
    intro r m
    cases List.mem_singleton.mp m
    exact h
  | @trans x y z _ _ h k =>
    refine Structural.invoke i (p := Structural.trans) (by simp [Structural.laws]) (env x y z z) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    cases List.mem_singleton.mp m
    exact k
  | @ap f g x y _ _ h k =>
    refine Structural.invoke i (p := Structural.ap) (by simp [Structural.laws]) (env f g x y) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    cases List.mem_singleton.mp m
    exact k
  | @yes x y a _ _ h k =>
    refine Structural.invoke i (Structural.unary_yes a) (env x y x y) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    cases List.mem_singleton.mp m
    exact k
  | @no x y a _ _ h k =>
    refine Structural.invoke i (Structural.unary_no a) (env x y x y) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    cases List.mem_singleton.mp m
    exact k
  | @le x y u v _ _ _ h k j =>
    refine Structural.invoke i (p := Structural.le) (by simp [Structural.laws]) (env x y u v) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    rcases List.mem_cons.mp m with rfl|m
    · exact k
    cases List.mem_singleton.mp m
    exact j
  | @nle x y u v _ _ _ h k j =>
    refine Structural.invoke i (p := Structural.nle) (by simp [Structural.laws]) (env x y u v) ?_
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    rcases List.mem_cons.mp m with rfl|m
    · exact k
    cases List.mem_singleton.mp m
    exact j
  | fire m σ _ h =>
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    exact Law.fire (contains k) σ h
  | contra m σ j k u _ _ n h =>
    obtain ⟨c,b,rfl⟩ := List.mem_map.mp m
    exact Law.contra contains_exception (contains b) σ j k u n h

theorem has_iff (l : List Law) (p : Claim) : Has (compile l) p ↔ Proves (base l) p :=
  ⟨decode,encode⟩

end Native

/-! ## Two-way reflection and elimination of checked ground lemmas -/

namespace Native

/-- One finite closed program per rule list, independent of every goal. -/
def theorems (l : List Law) := db (compile l)

def lookup (l : List Law) (p : Claim) :=
  Claim.nle (ExprQuotient.matchTerm (evidence p) ▹ theorems l) BOT

def query (l : List Law) (p : Claim) :=
  Claim.nle (search (checker (compile l)).check ▹ Term.quoteTree (evidence p)) BOT

def check (l : List Law) (p : Claim) (w : QuotedTree) :=
  Claim.nle ((checker (compile l)).check ▹ Term.quoteTree (evidence p) ▹ Term.quoteTree w) BOT

variable {b : Bundle} (i : Head.rules ⊆ b) (j : Certified b)
include i j

theorem reflect (l : List Law) (p : Claim) :
    Proves b (lookup l p) ↔ Proves (base l) p :=
  (Horn.reflect i j _ _).trans (has_iff ..)

theorem search (l : List Law) (p : Claim) :
    Proves b (query l p) ↔ Proves (base l) p :=
  (proof_search i j _ _).trans (has_iff ..)

theorem replay (l : List Law) (p : Claim) :
    (∃ w, Proves b (check l p w)) ↔ Proves (base l) p := by
  unfold check
  simp only [Machine.verify _ i j]
  exact (complete ..).trans (has_iff ..)

theorem install {l : List Law} {p : Claim} (h : Proves b (lookup l p)) :
    Signed.Conservative (base l) [assume p] := by
  have d := (reflect i j l p).mp h
  apply Signed.iff_local.mpr
  intro c m σ a q k
  cases List.mem_singleton.mp m
  cases k with
  | forward => exact Signed.lift (fun _ e => List.mem_append_left _ e) d
  | reverse _ _ e => cases e

omit i j in
theorem self (l : List Law) (h : Head.rules ⊆ base l) (k : Certified (base l)) (p : Claim) :
    Proves (base l) (lookup l p) ↔ Proves (base l) p := reflect h k l p

end Native

/-! ## The nine computation rules check themselves and the annihilator foundation -/

local notation "X" => Expr.var (0 : Nat)
local notation "Y" => Expr.var (1 : Nat)
local notation "Z" => Expr.var (2 : Nat)
local notation "TOP" => Expr.const Term.top
local notation "BOT" => Expr.const Term.bottom
local notation "J" => Expr.const Term.j
local notation "K" => Expr.const Term.k
local notation "S" => Expr.const Term.s
local infixl:70 " ⋆ " => Expr.app

namespace Native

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
