module

public import Hstar.Oracle.StreamWitness
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Hstar.Oracle.Profile
import Hstar.Oracle.GuardedGeneration
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.StreamComparison

/-! # One existential equation defines exactly analytic sets of streams

In the upper bound an arbitrary completed witness is a join of a sequence
of finite behaviors. Use a single stream of paired letters to supply the
input and the sequence simultaneously. The reverse implication realizes
a continuous map from Baire space.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open MeasureTheory
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open Generation (orbit orbit_at run)
open PartrecCompiler (num)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "G" => embed natGuard
local notation "B" => embed (Algebra.denote Term.b)

private def assemble (t : ℕ → ℕ) := ⨆ i, embed (Profile.val (t i))

private theorem assemble_onto (y : Completion) : ∃ t, assemble t = y := by
  classical
  obtain ⟨k,hk⟩ := Profile.onto ⊥
  let t := fun i => if embed (Profile.val i) ≤ y then i else k
  refine ⟨t, le_antisymm (iSup_le fun i => ?_) ?_⟩
  · dsimp only [t]
    split
    · assumption
    rw [hk]
    exact embed_bot_le _
  refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
  obtain ⟨i, hi⟩ := Profile.onto b.val
  refine le_iSup_of_le i ?_
  have le : embed (Profile.val i) ≤ y := hi.symm ▸ b.property
  simp only [t, ite_eq_left le, hi, le_refl]

/-- A stream of natural numbers can present any completed witness.
The decoder need only be a completed program. -/
theorem witness_decoder :
    ∃ (d : Completion) (read : (ℕ → ℕ) → Completion), Function.Surjective read ∧
      ∀ s x, Names (fun i => embed (num i)) s x → app d x = read s := by
  let values := table (fun i => embed (Profile.val i)) id
  let d := comp (orbit K R) (app B values)
  refine ⟨d, assemble, assemble_onto, fun s x hx => ?_⟩
  unfold d
  rw [comp_apply, orbit_at]
  refine iSup_congr fun i => ?_
  have e (n : ℕ) : run K R n = embed (num n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, app_embed]; rfl
  change app (comp values x) (run K R i) = _
  rw [e, comp_apply, hx i]
  exact names_table _ _ _

variable {α : Type} (a : α → Completion)

private def letter (z : α × ℕ) := pair (a z.1) (embed (Profile.val z.2))

private def unpack := concrete.push (comp G (app B concrete.hd))
  (comp (orbit K R) (app B concrete.tl))

private theorem unpack_at {u : ℕ → α × ℕ} {x : Completion} (hx : Names (letter a) u x) :
    app unpack x = pair (app G (comp concrete.hd x)) (assemble fun i => (u i).2) := by
  rw [unpack, push_at, comp_apply, comp_apply, orbit_at]
  refine congrArg (pair (app G (comp concrete.hd x))) (iSup_congr fun i => ?_)
  have e (n : ℕ) : run K R n = embed (num n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, app_embed]; rfl
  change app (comp concrete.tl x) (run K R i) = _
  rw [e, comp_apply, hx i, letter, tl_pair]

private theorem head_names {u : ℕ → α × ℕ} {x : Completion} (hx : Names (letter a) u x) :
    Names a (fun i => (u i).1) (comp concrete.hd x) := by
  intro i
  rw [comp_apply, hx i, letter, hd_pair]

variable {a} [TopologicalSpace α] [DiscreteTopology α] {P : Set (ℕ → α)}

theorem Solvable.analytic [PolishSpace α] (h : Solvable a P) : AnalyticSet P := by
  obtain ⟨f,g,h⟩ := h
  let fst := fun u : ℕ → α × ℕ => fun i => (u i).1
  let t := table (letter a)
  let L := comp f unpack
  let R' := comp g unpack
  let Q := {u | app L (t u) = app R' (t u)}
  have hQ : IsGδ Q := by
    rw [show Q = {u | app L (t u) ≤ app R' (t u)} ∩
      {u | app R' (t u) ≤ app L (t u)} from Set.ext fun _ => le_antisymm_iff]
    exact (comparison_isGδ (a := letter a) L R').inter (comparison_isGδ R' L)
  have image : P = fst '' Q := by
    ext s
    constructor
    · intro hs
      have valid : Names a s (app G (table a s)) := fun n =>
        (natGuard_num _ n).trans (names_table a s n)
      obtain ⟨y,hy⟩ := (h s _ valid).mp hs
      obtain ⟨v,rfl⟩ := assemble_onto y
      let u := fun i => (s i,v i)
      -- Guard the first projection before using it. Its behavior away
      -- from numerals could otherwise depend on the chosen witness.
      have e : app G (comp concrete.hd (t u)) = app G (table a s) := by
        exact (guard_eq _ _).mpr fun i =>
          (head_names a (names_table (letter a) u) i).trans (names_table a s i).symm
      refine ⟨u,?_,rfl⟩
      change app (comp f unpack) (t u) = app (comp g unpack) (t u)
      rw [comp_apply, comp_apply, unpack_at a (names_table (letter a) u), e]
      exact hy
    rintro ⟨u,hu,rfl⟩
    have hx := names_table (letter a) u
    have valid : Names a (fst u) (app G (comp concrete.hd (t u))) :=
      fun n => (natGuard_num _ n).trans (head_names a hx n)
    apply (h _ _ valid).mpr
    change app (comp f unpack) (table (letter a) u) =
      app (comp g unpack) (table (letter a) u) at hu
    rw [comp_apply, comp_apply, unpack_at a hx] at hu
    exact ⟨_,hu⟩
  rw [image]
  apply AnalyticSet.image_of_continuous _ (continuous_pi fun i =>
    continuous_fst.comp (continuous_apply i))
  obtain ⟨U,hU,eU⟩ := hQ.eq_iInter_nat
  rw [eU]
  apply AnalyticSet.iInter
  intro i
  simpa only [Set.image_id] using (hU i).analyticSet_image continuous_id

theorem solvable_iff [PolishSpace α] (ha : Separated a) :
    Solvable a P ↔ AnalyticSet P := by
  refine ⟨Solvable.analytic, fun h => ?_⟩
  rw [AnalyticSet] at h
  rcases h with rfl | ⟨F,hF,rfl⟩
  · exact solvable_empty
  exact solvable_range ha hF

end Hstar.Observation.Completion.StreamOrder
