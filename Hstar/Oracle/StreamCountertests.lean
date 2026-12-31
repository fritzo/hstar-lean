module

public import Hstar.Oracle.StreamSearchLimit
import Hstar.Oracle.CompletedOrder

/-! # A single equality guard outruns any countable collection of test inputs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)

open StreamOrder Dependent
open Cut.OpenModel (hd tl hd_pair tl_pair)

/-- Only one universally quantified equality guard. -/
theorem rule (f : Completion) :
    Baire.arrow (· = I) f ↔ ∀ x, checkLeft •ₐ x = checkRight •ₐ x → f •ₐ x = I := by
  simp only [Baire.arrow,Baire.streams,Bound.equate_iff]

theorem counterexample : Positive (fun f => ¬ Baire.arrow (· = I) f) := by
  have guard := equal (checkLeft ○ tl) (checkRight ○ tl)
  refine ⟨_,guard.and (equal (S •ₐ hd •ₐ tl) (K •ₐ I)).neg,fun f => ?_⟩
  simp only [rule,not_forall,exists_prop,comp_apply,subs_apply,tl_pair,hd_pair,k_apply]

/-- The test suite can include any countable set of completed oracles. -/
theorem escape {ι : Type} [Countable ι] (probe : ι → Completion)
    (k : ∀ i, Baire.streams.Has (probe i)) :
    ∃ f, (∀ i, f •ₐ probe i = I) ∧ ¬ Baire.arrow (· = I) f := by
  by_contra! h
  apply impossible (R := (· = I)) rfl (fun i => Dependent.bot_ne_id i)
  have p : Local (fun f => ∀ i, f •ₐ probe i = I) := by
    apply check
    intro i
    have m := equal (C •ₐ I •ₐ probe i) (K •ₐ I)
    simpa only [tran_apply,identity_apply,k_apply] using m
  have e : Baire.arrow (· = I) = (fun f => ∀ i, f •ₐ probe i = I) := by
    ext f
    exact ⟨fun g i => g _ (k i),h f⟩
  rw [e]
  exact p.positive

end Hstar.Observation.Completion.Discovery
