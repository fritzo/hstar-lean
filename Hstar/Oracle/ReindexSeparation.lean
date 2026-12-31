module

public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.ActionTuples

/-! # Distinct substitutions are incomparable by a finite tuple experiment -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
variable {m n l : ℕ} {s : Bundle}

variable (d : Direct.equations ⊆ s)
include d

theorem experiment (u : Fin n → Fin m) (xs : Fin m → Term) (i : Fin n) :
    Proves s (.eq (select u ▹ tuple xs ▹ project n i) (xs (u i))) := by
  apply Direct.basic d
  apply Delta.red.beta
  rw [Audit.act,Audit.act,select_at,tuple_at,rename_at,project_at]
  rfl

theorem distinguish (k : Spine.rules ⊆ s) {u v : Fin n → Fin m} (h : u ≠ v) :
    Proves s (.nle (select u) (select v)) := by
  obtain ⟨i,p⟩ : ∃ i, u i ≠ v i := Function.ne_iff.mp h
  let xs := fun j => if u i = j then Term.top else Term.bottom
  have first := experiment d u xs i
  have second := experiment d v xs i
  rw [show xs (u i) = Term.top by simp [xs]] at first
  rw [show xs (v i) = Term.bottom by simp [xs,p]] at second
  have t : Proves s (.nle Term.top Term.bottom) :=
    .fire (k (.tail _ (.tail _ (.tail _ (.head _))))) (fun _ => K) (fun _ r => nomatch r)
  exact Spine.lift k (Spine.lift k (.nle t (.symm first) (.symm second)))

theorem classify (k : Spine.rules ⊆ s) (c : Certified s) (u v : Fin n → Fin m) :
    (Proves s (.eq (select u) (select v)) ↔ u = v) ∧
    (Proves s (.nle (select u) (select v)) ↔ u ≠ v) := by
  constructor
  · constructor
    · intro j
      by_contra h
      exact (distinguish d k h).sound c (le_of_eq (j.sound c))
    rintro rfl
    exact .refl _
  refine ⟨?_,distinguish d k⟩
  rintro i rfl
  exact i.sound c le_rfl

end Hstar.Observation.Completion.Reflection.Work.Action
