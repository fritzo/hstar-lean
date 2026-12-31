module

public import Hstar.Oracle.GuardedUniverse
public import Hstar.Oracle.SubstitutionClosure
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Composition and restriction of guarded substitutions -/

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
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

namespace Guarded
variable (a : Guarded r)
include a

theorem row (g x : Completion) :
    r ⋅ g ⋅ x = status r ⋅ x ⋅ (g ⋅ (r ⋅ I ⋅ x)) :=
  (congrArg (fun z => z ⋅ g ⋅ x) a.recover.symm).trans (read_at ..)

theorem pulls (i : Test p) : Test (r ⋅ p) := by
  apply test_iff.mpr; intro x
  rw [a.row]
  rcases test_iff.mp a.1 x with j|j|j
  · exact .inl (by rw [j,bot_apply])
  · rw [j,identity_apply]; exact test_iff.mp i _
  exact .inr (.inr (by rw [j,top_apply]))

theorem composite (t : Completion) : status (r ◆ t) = r ⋅ status t := by
  apply ext_app; intro x; apply ext_app; intro g
  rw [status_at,comp_apply,a.2.row (status t),a.2.row (t ⋅ _)]
  rcases test_iff.mp a.1 x with i|i|i
  · simp only [i,bot_apply]
  · simp only [i,identity_apply,status_at]
  simp only [i,top_apply]

theorem compose (b : Guarded t) : Guarded (r ◆ t) := by
  refine ⟨by rw [a.composite]; exact a.pulls b.1,?_⟩
  intro g h
  simp only [comp_apply,b.2 g h,a.2 (t ⋅ _) (t ⋅ _)]

theorem extensive_iff : I ≤ r ↔ Lax r ∧ I ≤ r ⋅ I := by
  constructor
  · exact fun i => ⟨preserves_iff.mpr ⟨fun y => (identity_apply _).ge.trans
      (app_mono i le_rfl),a.2⟩,(identity_apply _).ge.trans (app_mono i le_rfl)⟩
  intro i
  apply le_of_app_le; intro g
  have e : g ◆ I = g := by apply ext_app; intro x; rw [comp_apply,identity_apply]
  rw [identity_apply]
  exact e.ge.trans ((comp_mono le_rfl i.2).trans ((lax_iff.mp i.1 ..).trans_eq
    (by rw [e])))

end Guarded

theorem status_mask (p : Completion) : status (S ⋅ p) = p := by
  apply ext_app; intro x; apply ext_app; intro y
  rw [status_at,subs_apply,k_apply]

theorem mask_iff : Guarded (S ⋅ p) ↔ Test p := by
  refine ⟨fun a => status_mask p ▸ a.1,fun i => ?_⟩
  apply guarded_iff.mpr
  refine ⟨Source.checked i,?_⟩
  apply ext_app; intro f; apply ext_app; intro x
  rw [read_at,subs_apply]
  simp only [Source.checked,identity_apply]

theorem project_status (f : Completion) : status (guards ⋅ f) = SEMI ◆ status f := by
  rw [guards_at,constants]; rfl

theorem reflected_semi (p : Completion) : status (guards ⋅ (S ⋅ p)) = SEMI ◆ p := by
  rw [project_status,status_mask]

theorem guards_lax (i : I ≤ f) : guards ⋅ f = substitutions ⋅ f := by
  have a := guards_fixed.mp (idempotent guard_closure f)
  exact le_antisymm ((guard_least (sub_lax _).guard).mpr (sub_up _))
    ((sub_least ((a.extensive_iff.mp (i.trans (guards_up _))).1)).mpr (guards_up _))

theorem guards_sandwich : V ◆ guards ◆ V = U := by
  apply ext_app; intro f
  have i : I ≤ V ⋅ f := le_of_app_le fun x => (identity_apply _).le.trans (le_closure ..)
  rw [comp_apply,comp_apply,guards_lax i,sub_iterate i]
  have k := congrArg (fun z => z ⋅ f) sandwich
  rwa [comp_apply,comp_apply,sub_iterate i] at k

end Domain
end Dependent
end Hstar.Observation.Completion
