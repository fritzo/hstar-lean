module

public import Hstar.Oracle.AgreementTests
import Hstar.Oracle.ReflectionDiagonal
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FiniteSemantics

/-! # The worst-case rank of exact agreement
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Agreement
open Generation DataTerms Shallow
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open Reflection.Finite Spelling
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
variable {a : Alphabet}
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

open Sequent
variable (h : a.Valid)
local notation "A(" p ")" => Sat h (Raw.cell a p)

theorem equivalent (d q : Raw) (e : Completion) :
    A(tight d q) e ↔ Sat h (agreement (Raw.cell a d) (Raw.cell a q)) e := by
  rw [tight_at,agreement,bound_at]
  simp only [iffQuery,meet_at,arrow_at,zeros_at,run_hd,run_tl,run_dot,comp_apply,tl_pair,
    hd_pair,pull_at,Basis.lift,run_push,push_at,← iff_iff_implies_and_implies]

theorem data_rank (a : Alphabet) (q : Raw) :
    (tight (Raw.dataAt a .fold) q).rank = q.rank + 1 := by
  rw [rank]
  exact congrArg Nat.succ (Nat.zero_max _)

theorem witness (q : Raw) (p : Completion) :
    ∃ w, A(tight (Raw.data a) q) (pair w p) := by
  obtain ⟨w,hw⟩ := hasKernels_iff.mpr h.toSplits.selectable.isolated
    (fun x => A(q) (pair x p))
  refine ⟨w,?_⟩
  rw [tight_at,hd_pair,tl_pair,Raw.data_eq]
  exact fun x b => hw _ ((guard_at h x).mp b)

/-- Even a body that ignores its datum can force the extra rank.
The all-nonzero witness demands failure on every datum. -/
theorem diagonal (d : Raw) {x : Completion} (hx : A(d) x) (n : ℕ) (p : Completion) :
    A(tight d ⟨n, second⟩) (pair TOP p) ↔ ¬ Holds n p := by
  rw [tight_at,hd_pair,tl_pair]
  have c (y : Completion) : A(⟨n, second⟩) (pair y p) ↔ Holds n p := by
    simp only [Sat,Raw.cell,run_code,Merge.value_second,tl_pair]
  simp only [c,top_apply]
  exact ⟨fun b k => Complement.apart.symm ((b x hx).mpr k),
    fun k _ _ => iff_of_false Complement.apart.symm k⟩

theorem optimal (d : Raw) {x : Completion} (hx : A(d) x) (n : ℕ) :
    ¬ Defines n (A(tight d ⟨n, second⟩)) := by
  intro b
  have m := b.precomp (app (value .pair) TOP)
  exact (Reflection.strict n).2 (m.congr (diagonal h d hx n))

theorem lower_bound (d : Raw) {x : Completion} (hx : A(d) x) (n : ℕ)
    {m : ℕ} (b : Defines m (A(tight d ⟨n, second⟩))) : n + 1 ≤ m := by
  by_contra! c
  exact optimal h d hx n (b.weaken (Nat.le_of_lt_succ c))

end Hstar.Observation.Completion.Reflection.Agreement
