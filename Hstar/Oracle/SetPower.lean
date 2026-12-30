module

public import Hstar.Oracle.SetElements
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Power sets, canonical representatives and their two orders
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation DataPrograms DataTerms
local notation "C" => embed (Algebra.denote Term.c)
variable {α : Type} {A : DataPrograms α}

/-- Run the inclusion test on all pairs of presentations. -/
def included := Orbit.shift (Orbit.shift (app subset equal))

theorem included_at (x y : Universe A) :
    Signals (app (app included ((sets A).point x)) ((sets A).point y))
      (members x ⊆ members y) := by
  have t (i j : A.Nodes) (hi : obj i = x) (hj : obj j = y) :
      Signals (app (app (app subset equal) i.val) j.val) (members x ⊆ members y) := by
    subst x y
    exact subset_signal i j (fun u _ v _ => equal_signal u v)
  rw [included,Orbit.shift_at]
  constructor
  · intro h
    apply point_const
    intro i hi
    rw [Orbit.shift_at]
    exact point_const _ fun j hj => (t i j hi hj).1 h
  intro h
  apply point_const
  intro i hi
  rw [Orbit.shift_at]
  exact point_const _ fun j hj => (t i j hi hj).2 h

def subsets (A : DataPrograms α) :=
  comp (app C (guard (sets A).enum)) (app C included)

theorem subsets_le (x : Universe A) (p b : Completion) :
    app (app (subsets A) ((sets A).point x)) p ≤ b ↔
      ∀ y : Universe A, members y ⊆ members x → app p ((sets A).point y) ≤ b := by
  rw [subsets,comp_apply,tran_apply,guard_apply,(sets A).enumerate,iSup_le_iff]
  simp only [subs_apply,tran_apply]
  constructor
  · intro h y hy
    have k := h y
    rwa [(included_at y x).1 hy,identity_apply] at k
  intro h y
  by_cases e : members y ⊆ members x
  · rw [(included_at y x).1 e,identity_apply]
    exact h y e
  rw [(included_at y x).2 e,bot_apply]
  exact embed_bot_le _

theorem subsets_at (x y : Universe A)
    (h : members y = {z | members z ⊆ members x}) :
    app (subsets A) ((sets A).point x) = elements y := by
  apply ext_app
  intro p
  apply le_antisymm
  · rw [subsets_le]
    exact fun z hz => elements_mem _ p (by rw [h]; exact hz)
  rw [elements_le,h]
  exact (subsets_le _ _ _).mp le_rfl

theorem point_order (x y : Universe A) : (sets A).point x ≤ (sets A).point y ↔ x = y := by
  refine ⟨fun h => ?_,fun e => e ▸ le_rfl⟩
  by_contra n
  have e := app_mono (le_refl (app (sets A).test ((sets A).point x))) h
  rw [(sets A).same,(sets A).diff x y n] at e
  exact Plotkin.idB_ne_bot (embedding.injective (le_antisymm e (embed_bot_le _)))

theorem no_inverse (A : DataPrograms α) (i : α) :
    ¬ ∃ f, ∀ x : Universe A, app f (elements x) = (sets A).point x := by
  rintro ⟨f,h⟩
  let a := empty A i
  have e : elements (obj a) ≤ elements (obj (add a a)) :=
    (elements_order _ _).mpr (by rw [members_add]; exact Set.subset_insert _ _)
  have k := app_mono (le_refl f) e
  rw [h,h,point_order] at k
  have j := congrArg members k
  rw [members_add,show a = empty A i from rfl,members_empty] at j
  simp at j

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def outTerm (d : DataTerms) := shift (scanTerm ◆ shift (d.trees.collapse equalTerm))

def includedTerm := shift (shift (subsetTerm ▹ equalTerm))

def subsetsTerm (d : DataTerms) :=
  (Term.c ▹ (selectorTerm ▹ (d.trees.quotient equalTerm).enum)) ◆ (Term.c ▹ includedTerm)

theorem value_out {d : DataTerms} (h : d.Spells A) : value (outTerm d) = out A := by
  simp only [outTerm,shift,value_app,value_comp,value_scan,value_present h]
  rfl

theorem value_included : value includedTerm = included := by
  simp only [includedTerm,shift,value_app,value_subset,value_equal]
  rfl

theorem value_subsets {d : DataTerms} (h : d.Spells A) :
    value (subsetsTerm d) = subsets A := by
  simp only [subsetsTerm,value_comp,value_app,(spells_sets h).enum,value_included]
  rfl

end Hstar.Observation.Completion.Insertion
