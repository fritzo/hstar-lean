module

public import Hstar.A.Leastness
import Mathlib.Tactic.TFAE
public import Hstar.GenericABind.Adequacy
import Hstar.GenericABind.ConcreteAdequacy
import Hstar.GenericABind.Basis

/-! The operational and exact-pair characterizations of the finite A constructor. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code Behavior Completion)
open Observation.Behavior

private theorem observes_a_arguments (xs : List Term) :
    Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA) ↔
      applyList aConstructor (xs.map Algebra.denote) ≠ ⊥ := by
  let m := xs.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) SKJA.a
  have insert_eq (ys : List Term) (t : SKJA) :
      (ys.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) t).insert genericA =
        ys.foldl (fun u x => u.app (.code (Code.ofTerm x))) (t.insert genericA) := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih => exact ih _
  have compile_eq (ys : List Term) (t : SKJA) :
      Behavior.ofCode ((ys.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) t).compile
        (.ofTerm .aConstructor)) =
        applyList (Behavior.ofCode (t.compile (.ofTerm .aConstructor))) (ys.map Algebra.denote) := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih =>
      rw [List.foldl_cons, List.map_cons, applyList, ih]
      rw [SKJA.compile]
      rw [denote_eq]
      rfl
  have h := (closed_adequacy m).trans (converges_iff_ne_bot _)
  dsimp only [m] at h
  rw [insert_eq, compile_eq, SKJA.insert, SKJA.compile, ← denote_eq] at h
  exact h

/-- The generic machine determines the concrete behavior by all finite closed SKJ stacks. -/
theorem eq_aConstructor_iff_generic (a : Behavior) :
    a = aConstructor ↔ ∀ xs : List Term, applyList a (xs.map Algebra.denote) ≠ ⊥ ↔
      Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA) := by
  constructor
  · rintro rfl xs
    exact (observes_a_arguments xs).symm
  · intro h
    have ht (args : List Code) : args ∈ a.traces ↔ args ∈ aConstructor.traces := by
      obtain ⟨xs, hxs⟩ := term_arguments args
      rw [trace_iff_applyList_ne_bot, trace_iff_applyList_ne_bot, ← hxs]
      exact (h xs).trans (observes_a_arguments xs)
    exact le_antisymm ((traces_le_iff _ _).mp fun _ ha => (ht _).mp ha)
      ((traces_le_iff _ _).mp fun _ ha => (ht _).mpr ha)

theorem a_tfae_operational (a : Behavior) :
    List.TFAE [Completion.embed a = Completion.A, a = aConstructor, ASpec a,
      ∀ xs : List Term, applyList a (xs.map Algebra.denote) ≠ ⊥ ↔
        Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA)] := by
  tfae_have 1 ↔ 2 := (a_tfae a).out 1 2
  tfae_have 2 ↔ 3 := (a_tfae a).out 2 3
  tfae_have 2 ↔ 4 := eq_aConstructor_iff_generic a
  tfae_finish

end Hstar.GenericABind

namespace Hstar.Observation.Behavior

/-- The Horn specification still characterizes A with inclusion restricted to exact pairs. -/
theorem eq_aConstructor_iff_aTheory_exact {a : Behavior} :
    a = aConstructor ↔
      app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
      (∀ g f, app a (app (app (Algebra.denote .b)
        (app (Algebra.denote .b) g)) f) ≤ app g (app a f)) ∧
      (∀ r s, Algebra.comp r s = Algebra.denote .identity → Algebra.pair r s ≤ a) := by
  constructor
  · rintro rfl
    obtain ⟨hb, hnat, hpair⟩ := aSpec_aConstructor
    exact ⟨hb, hnat, fun r s he => hpair r s he.le⟩
  · rintro ⟨hb, hnat, hpair⟩
    refine le_antisymm (le_aConstructor_of_comp_natural hb hnat) ((Completion.embed_le_iff _ _).mp ?_)
    change Completion.embed (Algebra.denote .aConstructor) ≤ _
    rw [Completion.aConstructor_eq_A, Completion.A_eq_sSup_exactPairs]
    apply sSup_le
    rintro c ⟨r, s, he, rfl⟩
    exact (Completion.embed_le_iff _ _).mpr (hpair r s he)

end Hstar.Observation.Behavior
