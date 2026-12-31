module

public import Hstar.Oracle.ComparisonSearch
public import Hstar.Oracle.OpenModel
import Hstar.Oracle.StreamAnalytic
import Hstar.Oracle.CompletedOrder
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Positive search with a completed witness gives an analytic set -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "B" => embed (Algebra.denote Term.b)
open StreamOrder MeasureTheory
open PartrecCompiler (num)
local notation "G" => embed natGuard
local notation "letters" => (fun i => embed (num i))

open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)

abbrev RealInput := ℕ → ℕ
abbrev Tracks := ℕ → ℕ × ℕ

def tracks (z : ℕ × ℕ) := pair (letters z.1) (letters z.2)

theorem split (u : Tracks) :
    Names letters (fun i => (u i).1) (hd ○ table tracks u) ∧
    Names letters (fun i => (u i).2) (tl ○ table tracks u) := by
  constructor <;> intro n <;> rw [comp_apply,names_table tracks u n,tracks]
  · exact hd_pair ..
  exact tl_pair ..

/-- One shared witness may be any completed program. The observed input
must have the specified meaning on every name for a stream. -/
theorem project {U : Set RealInput} {Q : Completion → Prop} (h : Local Q)
    (k : ∀ s x, Names letters s x → (s ∈ U ↔ ∃ y, Q (pair x y))) : AnalyticSet U := by
  obtain ⟨d,read,onto,decode⟩ := witness_decoder
  let p := push (G ○ (B •ₐ hd)) (d ○ (B •ₐ tl))
  let first := fun u : Tracks => fun i => (u i).1
  let second := fun u : Tracks => fun i => (u i).2
  have a (u : Tracks) : p •ₐ table tracks u =
      pair (G •ₐ (hd ○ table tracks u)) (read (second u)) := by
    unfold p
    rw [push_at,comp_apply,comp_apply]
    exact congrArg (pair _) (decode _ _ (split u).2)
  have image : U = first '' {u | Q (p •ₐ table tracks u)} := by
    ext s
    constructor
    · intro hs
      have valid : Names letters s (G •ₐ table letters s) :=
        fun i => (natGuard_num _ i).trans (names_table letters s i)
      obtain ⟨y,hy⟩ := (k s _ valid).mp hs
      obtain ⟨v,rfl⟩ := onto y
      let u : Tracks := fun i => (s i,v i)
      refine ⟨u,?_,rfl⟩
      change Q (p •ₐ table tracks u)
      rw [a]
      have eq : G •ₐ (hd ○ table tracks u) = G •ₐ table letters s :=
        (guard_eq _ _).mpr fun i => ((split u).1 i).trans (names_table letters s i).symm
      rw [eq]
      exact hy
    rintro ⟨u,hu,rfl⟩
    have valid : Names letters (first u) (G •ₐ (hd ○ table tracks u)) :=
      fun i => (natGuard_num _ i).trans ((split u).1 i)
    apply (k _ _ valid).mpr
    exact ⟨read (second u),by rw [← a]; exact hu⟩
  rw [image]
  exact (h tracks p).analyticSet_image
    (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).measurable

end Hstar.Observation.Completion.Discovery
