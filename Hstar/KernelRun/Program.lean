module

public import Hstar.KernelRun.Structural

/-! # Exact self-interpretation of all finitely presented signed Horn theories -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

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

end Hstar.KernelRun
