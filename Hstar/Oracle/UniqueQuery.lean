module

public import Hstar.Oracle.UniqueSeed
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.MergeSwitch

/-! # One equation detects failure of uniqueness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.UniqueFix
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Reflection Reflection.Merge DataTerms
open Reflection.Formal (first second pointwise push)
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- The witness pairs a second fixed point with a separating observer. -/
def testTerm : Term :=
  let x := first ◆ second
  let p := second ◆ second
  let q := push (pointwise first x)
    (push (pointwise p x) (pointwise p (Term.leastFixedPoint ◆ first)))
  curry ▹ push q (push x (Term.k ▹ (Term.pair ▹ Term.top ▹ Term.bottom)))

theorem witness_at (f w : Completion) :
    app (app (value testTerm) f) w =
      pair (pair (app f (app hd w)) (pair (app (app tl w) (app hd w))
        (app (app tl w) (app Y f)))) (pair (app hd w) (pair TOP BOT)) := by
  simp only [testTerm,curry_at,pair_at,point_at,value_comp,comp_apply,
    value_first,value_second,hd_pair,tl_pair]
  simp only [value_app,value_top,value_bot]
  rw [show value .k = K by rfl,k_apply]
  rfl

theorem noRoot (f : Completion) : NoRoot (app (value testTerm) f) ↔ UniqueFix f := by
  simp only [NoRoot,witness_at,hd_pair,tl_pair,ne_eq,Cut.OpenModel.pair_eq]
  constructor
  · intro h
    apply iff_fixed.mpr
    refine ⟨_,(unfold f).symm,fun x e => le_antisymm ?_ (Y_le e.le)⟩
    by_contra ne
    obtain ⟨p,t,b⟩ := (separated_iff _ _).mpr ne
    apply h (pair x p)
    rw [hd_pair,tl_pair]
    exact ⟨e,t,b⟩
  rintro u w ⟨e,t,b⟩
  exact (separated_iff _ _).mp ⟨_,t,b⟩ (u.solve e).le

/-- Pair an extra seed with the ordinary witness. -/
def seedTerm : Term :=
  let a := pointwise (Term.j ◆ (Term.k ◆ first ◆ second)) first
  curry ▹ pointwise (testTerm ◆ a) (second ◆ second)

theorem seed_at (f w : Completion) :
    app (app (value seedTerm) f) w =
      app (app (value testTerm) (app K (app hd w) ⊔ f)) (app tl w) := by
  simp only [seedTerm,curry_at,point_at,value_comp,comp_apply,
    value_first,value_second,hd_pair,tl_pair]
  rw [show value .j = embed (Algebra.denote .j) by rfl,j_apply]
  rfl

theorem noRoot_seed (f : Completion) : NoRoot (app (value seedTerm) f) ↔ Seeded f := by
  rw [Seeded.iff_unique]
  simp only [← noRoot,NoRoot,seed_at]
  exact ⟨fun h a w => by simpa only [hd_pair,tl_pair] using h (pair a w),fun h _ => h _ _⟩

end Hstar.Observation.Completion.UniqueFix
