module

public import Hstar.Oracle.SetStages
public import Hstar.Oracle.SetRecursion

/-! # The power set stages form a discrete datatype ordered by membership
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion

open Generation DataPrograms DataTerms
variable {α : Type} (A : DataPrograms α) (i : α)

theorem stage_subset (m n : ℕ) :
    members (stage A i m) ⊆ members (stage A i n) ↔ m ≤ n :=
  (stage_strict A i).le_iff_le

theorem stage_member (m n : ℕ) : stage A i m ∈ members (stage A i n) ↔ m < n := by
  cases n with
  | zero => simp [stage_zero]
  | succ n => rw [stage_succ,stage_subset,Nat.lt_succ_iff]

theorem stage_injective : Function.Injective (stage A i) :=
  fun _ _ h => (stage_strict A i).injective (congrArg members h)

/-- Reuse the quotient equality test. The stage number indexes the proof only. -/
def stages : DataPrograms ℕ where
  point n := (sets A).point (stage A i n)
  enum := orbit (start A i) (powerObject A)
  test := (sets A).test
  enumerate p := by rw [orbit_at]; simp only [run_stage]
  same n := (sets A).same _
  diff _ _ h := (sets A).diff _ _ ((stage_injective A i).ne h)

theorem successor (n : ℕ) :
    app (powerObject A) ((stages A i).point n) = (stages A i).point (n + 1) :=
  powerObject_at _ _ (power i _).choose_spec

theorem stage_order (m n : ℕ) :
    Signals (app (app member ((stages A i).point n)) ((stages A i).point m)) (m < n) :=
  (member_signal _ _).congr (stage_member A i m n)

theorem stage_link (m n : ℕ) : (stages A i).link member n m ↔ m < n :=
  (link_iff _ _).trans (stage_member A i m n)

theorem stage_recursion : Seeded ((stages A i).rows member) := by
  apply rows_seeded
  exact Subrelation.wf (fun {_ _} h => (stage_link A i _ _).mp h) Nat.lt_wfRel.wf

theorem stage_body (f : Completion) :
    Seeded (DataEnum.body (orbit (start A i) (powerObject A)) member f) := by
  have h : (stages A i).Clean member := by
    apply (clean_iff _ _).mpr
    exact fun _ _ => ((sets A).clean_iff _).mp (member_base A) _ _
  exact DataEnum.seeded ⟨_,stages A i,rfl⟩ h (stage_recursion A i).unique f

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def stageTerms (d : DataTerms) (z : Term) : DataTerms :=
  let a := d.trees.collapse equalTerm ▹ (Term.inl ▹ z)
  ⟨(Term.c ▹ Term.identity ▹ a) ◆ (Term.closure ▹ shift (powerTerm d)),
    (d.trees.quotient equalTerm).test⟩

theorem spells_stages {d : DataTerms} {z : Term} (h : d.Spells A) (e : value z = A.point i) :
    (stageTerms d z).Spells (stages A i) := by
  constructor
  · simp only [stageTerms,shift,value_app,value_comp,e,value_present h,value_power h]
    rfl
  exact (spells_sets h).test

end Hstar.Observation.Completion.Insertion
