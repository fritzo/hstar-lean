module

public import Hstar.Oracle.SetSubsets
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.InsertionPrograms
import Hstar.Oracle.SetElements

/-! # Canonical power sets as enumerations of all presentations
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion

open DataPrograms DataTerms Generation ClosedLambda
local notation "C" => embed (Algebra.denote Term.c)
local notation "ap" => Behavior.app
variable {α : Type} {A : DataPrograms α}

def powerExpr : Expr (Fin 2) :=
  .const everyTerm ⋆ (.const .c ⋆ (.const subsetTerm ⋆ .const equalTerm) ⋆ v1) ⋆ v0 ⋆
    (.const partsTerm ⋆
      (.const .c ⋆ (.const .b ⋆ .const scanTerm ⋆ .const equalTerm) ⋆ v0) ⋆ v1)

def powerTest := Expr.closeFin powerExpr.bindFin.bindFin

theorem powerTest_at (x t : Completion) :
    app (app (value powerTest) x) t =
      app (app (app every (app (app C (app subset equal)) x)) t)
        (app (app parts (app (app C (comp scan equal)) t)) x) := by
  rw [← value_every,← value_subset,← value_equal,← value_scan]
  unfold parts value
  approximate_completion
  change ap (ap (lam2 powerExpr) _) _ = _
  unfold powerExpr
  beta

theorem power_signal (x t : A.Nodes) :
    Signals (app (app (value powerTest) x.val) t.val)
      (members (obj t) = {z | members z ⊆ members (obj x)}) := by
  rw [powerTest_at]
  have k : Signals (app (app every (app (app C (app subset equal)) x.val)) t.val)
      (∀ i, Child t i → members (obj i) ⊆ members (obj x)) := by
    apply every_signal
    intro i _
    rw [tran_apply]
    exact subset_signal i x (fun u _ v _ => equal_signal u v)
  let P := fun s => ∀ z : Universe A, members z = s → z ∈ members (obj t)
  have l : Signals (app (app parts (app (app C (comp scan equal)) t.val)) x.val)
      (∀ s ⊆ members (obj x), P s) := by
    apply parts_signal
    intro z
    rw [tran_apply,comp_apply]
    apply (some_signal t (P := fun i => obj z = obj i) (fun i _ => equal_signal z i)).congr
    constructor
    · rintro ⟨i,hi,e⟩ w hw
      exact (Matching.member_at _ _).mpr ⟨i,hi,e.symm.trans ((members_injective A hw).symm)⟩
    intro h
    obtain ⟨i,hi,e⟩ := (Matching.member_at _ _).mp (h (obj z) rfl)
    exact ⟨i,hi,e.symm⟩
  apply (k.and l).congr
  constructor
  · rintro ⟨h,g⟩
    refine Set.Subset.antisymm ?_ (fun z hz => g _ hz z rfl)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (Matching.member_at _ _).mp hz
    exact h i hi
  intro e
  constructor
  · intro i hi
    have h : obj i ∈ members (obj t) := (Matching.member_at _ _).mpr ⟨i,hi,rfl⟩
    rw [e] at h
    exact h
  intro s hs z hz
  rw [e]
  change members z ⊆ _
  rwa [hz]

def powerObject (A : DataPrograms α) := app box (A.trees.collapse (value powerTest))

theorem powerObject_at (x y : Universe A) (h : members y = {z | members z ⊆ members x}) :
    app (powerObject A) ((sets A).point x) = (sets A).point y := by
  rw [powerObject,box_at]
  apply point_const
  rintro i rfl
  apply ext_app
  intro p
  rw [DataPrograms.collapse,tran_apply,rows_at]
  have t (j : A.Nodes) : Signals
      (app (app (value powerTest) i.val) (A.trees.point j)) (obj j = y) := by
    apply (power_signal i j).congr
    rw [← h,(members_injective A).eq_iff]
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases k : obj j = y
    · rw [(t j).1 k,identity_apply]
      exact (point_le y p _).mp le_rfl j k
    rw [(t j).2 k,bot_apply]
    exact embed_bot_le _
  rw [point_le]
  intro j k
  apply le_iSup_of_le j
  rw [(t j).1 k,identity_apply]
  exact le_rfl

def powerTerm (d : DataTerms) := Term.app (.app .c .identity) (d.trees.collapse powerTest)

theorem value_power {d : DataTerms} (h : d.Spells A) :
    value (powerTerm d) = powerObject A := by
  rw [powerTerm,value_app,value_app,h.trees.collapse]
  rfl

end Hstar.Observation.Completion.Insertion
