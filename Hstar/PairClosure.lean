module

public import Hstar.ObservationCompletion

/-!
# Finite pair closure with a specified finite seed list

This is the pair enumeration construction parameterized by its finite
seeds. Its unfolding stages are finite lists. The resulting finite SKJ
term realizes exactly the generated Church-pair supremum, also in the
completed observation order. Soundness requires only seed admissibility.
-/

@[expose] public section

namespace Hstar

namespace Term

def pairStepFrom (seeds : List (Term × Term)) : Term :=
  Expr.close (Expr.abstract
    (.app (.app (.const .j) (.var none))
      (.app (.app (.const .j) (.const (pairList seeds)))
        (.app (.app (.const .j) (.app (.var none) (.const .postPair)))
          (.app (.app (.const .j) (.app (.var none) (.const .prePair)))
            (.app (.app (.const .combinePairs) (.var none)) (.var none)))))))

def pairClosure (seeds : List (Term × Term)) : Term :=
  .app .leastFixedPoint (pairStepFrom seeds)

end Term

namespace Observation.Behavior

def seedValues (seeds : List (Term × Term)) : List PairData :=
  seeds.map (fun p => (Algebra.denote p.1, Algebra.denote p.2))

def pairStepWith (seeds : List PairData) (a : Behavior) : Behavior :=
  a ⊔ (pairFold seeds ⊔ (app a (Algebra.denote .postPair) ⊔
    (app a (Algebra.denote .prePair) ⊔ app (app (Algebra.denote .combinePairs) a) a)))

def nextPairList (seeds ps : List PairData) : List PairData :=
  ps ++ (seeds ++ (ps.map postPair ++ (ps.map prePair ++
    ps.flatMap (fun p => ps.map (composePair p)))))

def pairStages (seeds : List PairData) : Nat → List PairData
  | 0 => []
  | n + 1 => nextPairList seeds (pairStages seeds n)

def pairClosure (seeds : List (Term × Term)) : Behavior :=
  fixed (Algebra.denote (Term.pairStepFrom seeds))

inductive GeneratedFrom (seeds : List PairData) : PairData → Prop where
  | seed {p : PairData} : p ∈ seeds → GeneratedFrom seeds p
  | post {p : PairData} : GeneratedFrom seeds p → GeneratedFrom seeds (postPair p)
  | pre {p : PairData} : GeneratedFrom seeds p → GeneratedFrom seeds (prePair p)
  | comp {p q : PairData} : GeneratedFrom seeds p → GeneratedFrom seeds q →
      GeneratedFrom seeds (composePair p q)

theorem GeneratedFrom.admissible {seeds : List PairData}
    (hs : ∀ p ∈ seeds, Algebra.Admissible p.1 p.2)
    {p : PairData} (hp : GeneratedFrom seeds p) : Algebra.Admissible p.1 p.2 := by
  induction hp with
  | seed hp => exact hs _ hp
  | post _ ih => exact Algebra.admissible_post ih
  | pre _ ih => exact Algebra.admissible_pre ih
  | comp _ _ ih ih' => exact Algebra.admissible_comp ih ih'

theorem pairStepFrom_apply (seeds : List (Term × Term)) (a : Behavior) :
    app (Algebra.denote (Term.pairStepFrom seeds)) a = pairStepWith (seedValues seeds) a := by
  change Algebra.app (Algebra.denote (Term.pairStepFrom seeds)) a = _
  simp only [Term.pairStepFrom, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend, Algebra.j_apply, denote_pairList]
  rfl

theorem pairStepWith_fold (seeds ps : List PairData) :
    pairStepWith seeds (pairFold ps) = pairFold (nextPairList seeds ps) := by
  rw [pairStepWith, pairFold_post, pairFold_pre, pairFold_combine]
  simp only [nextPairList, pairFold_append]

theorem unfold_pairStepFrom (seeds : List (Term × Term)) (n : Nat) :
    unfold (Algebra.denote (Term.pairStepFrom seeds)) n =
      pairFold (pairStages (seedValues seeds) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unfold, ih, pairStepFrom_apply, pairStepWith_fold]; rfl

theorem pairStages_generated (seeds : List PairData) (n : Nat) :
    ∀ p ∈ pairStages seeds n, GeneratedFrom seeds p := by
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    intro p hp
    change p ∈ nextPairList seeds (pairStages seeds n) at hp
    simp only [nextPairList, List.mem_append] at hp
    rcases hp with hp | hp | hp | hp | hp
    · exact ih p hp
    · exact .seed hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact .post (ih q hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact .pre (ih q hq)
    · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact .comp (ih q hq) (ih r hr)

theorem pairClosure_closed (seeds : List (Term × Term)) :
    pairFold (seedValues seeds) ≤ pairClosure seeds ∧
    app (pairClosure seeds) (Algebra.denote .postPair) ≤ pairClosure seeds ∧
    app (pairClosure seeds) (Algebra.denote .prePair) ≤ pairClosure seeds ∧
    app (app (Algebra.denote .combinePairs) (pairClosure seeds)) (pairClosure seeds) ≤
      pairClosure seeds := by
  have hh : pairStepWith (seedValues seeds) (pairClosure seeds) ≤ pairClosure seeds := by
    rw [← pairStepFrom_apply]
    exact (fixed_unfold (Algebra.denote (Term.pairStepFrom seeds))).symm.le
  simp only [pairStepWith, sup_le_iff] at hh
  exact hh.2

theorem GeneratedFrom.le_pairClosure {seeds : List (Term × Term)} {p : PairData}
    (hp : GeneratedFrom (seedValues seeds) p) :
    Algebra.pair p.1 p.2 ≤ pairClosure seeds := by
  induction hp with
  | seed hp =>
    exact ((pairFold_le_iff _ _).mp le_rfl _ hp).trans (pairClosure_closed seeds).1
  | post _ ih =>
    have hh := app_mono ih (le_refl (Algebra.denote .postPair : Behavior))
    rw [pair_apply, postPair_apply] at hh
    exact hh.trans (pairClosure_closed seeds).2.1
  | pre _ ih =>
    have hh := app_mono ih (le_refl (Algebra.denote .prePair : Behavior))
    rw [pair_apply, prePair_apply] at hh
    exact hh.trans (pairClosure_closed seeds).2.2.1
  | comp _ _ ih ih' =>
    have hh := app_mono (app_mono
      (le_refl (Algebra.denote .combinePairs : Behavior)) ih) ih'
    rw [combinePairs_apply, pair_apply, composeFrom_apply, pair_apply, composePair_apply] at hh
    exact hh.trans (pairClosure_closed seeds).2.2.2

theorem denote_pairClosure (seeds : List (Term × Term)) :
    (Algebra.denote (Term.pairClosure seeds) : Behavior) = pairClosure seeds :=
  leastFixedPoint_apply _

end Observation.Behavior

namespace Observation.Completion

open Behavior (PairData GeneratedFrom pairClosure seedValues)

/-- Exactness against arbitrary completed upper bounds, not just definable ones. -/
theorem embed_pairClosure_le_iff (seeds : List (Term × Term)) (z : Completion) :
    embed (pairClosure seeds) ≤ z ↔
      ∀ p : PairData, GeneratedFrom (seedValues seeds) p → embed (Algebra.pair p.1 p.2) ≤ z := by
  constructor
  · intro h p hp
    exact ((embed_le_iff _ _).mpr hp.le_pairClosure).trans h
  · intro h
    rw [pairClosure, embed_fixed_le_iff]
    intro n
    rw [Behavior.unfold_pairStepFrom]
    apply (embed_pairFold_le_iff _ _).mpr
    intro p hp
    exact h p (Behavior.pairStages_generated _ n p hp)

theorem pairClosure_sound (seeds : List (Term × Term))
    (hs : ∀ p ∈ seedValues seeds, Algebra.Admissible p.1 p.2) :
    embed (pairClosure seeds) ≤ A := by
  apply (embed_pairClosure_le_iff seeds A).mpr
  intro p hp
  exact le_sSup ⟨p.1, p.2, hp.admissible hs, rfl⟩

theorem ADefinable_of_pairClosure_complete (seeds : List (Term × Term))
    (hs : ∀ p ∈ seedValues seeds, Algebra.Admissible p.1 p.2)
    (hc : ∀ r s : Behavior, Algebra.Admissible r s → Algebra.pair r s ≤ pairClosure seeds) :
    ADefinable := by
  refine ⟨Term.pairClosure seeds, ?_⟩
  rw [Behavior.denote_pairClosure]
  apply (pairClosure_sound seeds hs).antisymm
  apply sSup_le
  rintro c ⟨r, sec, hadm, rfl⟩
  exact (embed_le_iff _ _).mpr (hc r sec hadm)

end Observation.Completion
end Hstar
