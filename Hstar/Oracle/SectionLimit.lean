module

public import Hstar.Oracle.DenseSections
public import Hstar.Oracle.UniqueRows
import Hstar.Oracle.CompletedOrder

/-! # A unique recursive section with a nonunique fiber

A parameter controls which successor edges exist in a graph. Finite
truncations disable all sufficiently late edges. At the limit there
is an infinite path, with multiple fixed points in the fiber.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
open Generation
namespace Infinite
variable (A : DataPrograms ℕ) (s : Completion)

def edges := S ⋅ (C ◆ A.test ◆ s)
def family := Orbit.shift (guard A.enum) ◆ (C ⋅ B) ◆ edges A s

theorem family_at (p : Completion) : family A s ⋅ p = A.rows (edges A s ⋅ p) := by
  rw [family,comp_apply,comp_apply,Orbit.shift,tran_apply]
  rfl

def Next := ∀ i, s ⋅ A.point i = A.point (i + 1)

variable (step : Next A s)
include step

theorem edge (p : Completion) (i j : ℕ) :
    A.gate (edges A s ⋅ p) i j = if i + 1 = j then p ⋅ A.point i else BOT := by
  rw [DataPrograms.gate,edges,subs_apply,comp_apply,comp_apply,step,tran_apply]
  split
  · next k => rw [k,A.same,identity_apply]
  · next k => rw [A.diff _ _ k,bot_apply]

theorem local_unique {p : Completion} (e : Bounded A p) :
    UniqueFix (family A s ⋅ p) := by
  rw [family_at]
  apply (A.rows_seeded _ _).unique
  obtain ⟨n,k⟩ := e
  refine Subrelation.wf ?_ (measure (fun i : ℕ => n - i)).wf
  intro j i
  simp only [DataPrograms.link,edge A s step]
  by_cases a : i + 1 = j
  · rw [ite_eq_left a]
    intro h
    have t : ¬ n ≤ i := fun b => h (k i b)
    change n - j < n - i
    omega
  rw [ite_eq_right a]
  exact fun h => (h rfl).elim

theorem global_unique : UniqueFix ((space A).act (family A s)) :=
  (split A).dense_unique (dense A) (fun _ _ => local_unique A s step)

def full := A.restrict ⋅ (K ⋅ I)

omit step in
theorem admitted : (space A).Has (full A) := Source.image_iff.mpr ⟨_,rfl⟩

theorem local_failure : ¬UniqueFix (family A s ⋅ full A) := by
  rw [family_at,A.rows_iff]
  · intro w
    have f (i : ℕ) : False := by
      induction i using w.induction with
      | h i ih =>
        apply ih (i + 1)
        rw [DataPrograms.link,edge A s step,ite_eq_left rfl,full,A.restrict_at,k_apply]
        exact Ne.symm bot_ne_id
    exact f 0
  apply (A.clean_iff _).mpr
  intro i j
  rw [edge A s step,full,A.restrict_at,k_apply]
  split
  · exact identity_apply _
  exact bot_apply _

end Infinite
end Dependent
end Hstar.Observation.Completion
