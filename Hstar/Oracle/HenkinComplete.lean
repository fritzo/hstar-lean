module

public import Hstar.Oracle.HenkinQuotient
public import Hstar.Oracle.MembershipModels
import Hstar.Oracle.HenkinConnectives
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! # Completeness for membership sentences by a countable model
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
namespace Chain
variable (c : Chain) {n : Nat}

theorem extend (σ : Fin n → Nat) (i : Nat) :
    Fin.cases (c.name i) (c.name ∘ σ) = c.name ∘ Fin.cases i σ := by
  funext j
  cases j using Fin.cases <;> rfl

theorem truth (p : Formula n) (σ : Fin n → Nat) :
    p.trueAt c.relation (c.name ∘ σ) ↔ c.Has p σ := by
  induction p with
  | eq i j => exact c.eq_iff (σ i) (σ j)
  | mem => rfl
  | neg p ih => rw [Formula.trueAt,c.neg,ih]
  | and p q ih jh => rw [Formula.trueAt,c.has_and,ih,jh]
  | or p q ih jh => rw [Formula.trueAt,c.has_or,ih,jh]
  | imp p q ih jh => rw [Formula.trueAt,c.has_imp,ih,jh]
  | iff p q ih jh => rw [Formula.trueAt,c.has_iff,ih,jh]
  | all p ih =>
    rw [Formula.trueAt,c.has_all]
    constructor
    · intro h i
      rw [← ih,← extend]
      exact h _
    intro k x
    induction x using Quotient.inductionOn with
    | _ i =>
      change p.trueAt _ (Fin.cases (c.name i) _)
      rw [extend,ih]
      exact k _
  | ex p ih =>
    rw [Formula.trueAt,c.has_ex]
    constructor
    · rintro ⟨x,h⟩
      induction x using Quotient.inductionOn with
      | _ i =>
        change p.trueAt _ (Fin.cases (c.name i) _) at h
        rw [extend,ih] at h
        exact ⟨_,h⟩
    rintro ⟨i,k⟩
    exact ⟨c.name i,by rwa [extend,ih]⟩

theorem initial {l : List Sentence} (i : c.ctx 0 = l.map Formula.shift) :
    models c.relation l := by
  intro p h
  have e : Fin.elim0 = c.name ∘ (Fin.elim0 : Fin 0 → Nat) := funext fun a => Fin.elim0 a
  rw [holds,e,c.truth]
  refine c.keep (t := 0) (fun a => Fin.elim0 a) ?_
  have g : pos 0 ∘ (Fin.elim0 : Fin 0 → Nat) = Fin.succ := funext fun a => Fin.elim0 a
  rw [i,inst,g]
  exact List.mem_map_of_mem (f := Formula.shift) h
end Chain

/-- A syntactically consistent finite context has a model on a quotient of names. -/
theorem model {l : List Sentence} (h : Good l) : ∃ c : Chain, models c.relation l := by
  obtain ⟨c,i⟩ := start h
  exact ⟨c,c.initial i⟩

theorem complete (t : List Sentence) (p : Sentence)
    (h : ∀ {α : Type} (r : α → α → Prop), models r t → holds r p) :
    Nonempty (Proof t p) := by
  by_cases k : Good (p.neg :: t)
  · obtain ⟨c,m⟩ := model k
    exact (m _ (.head _) (h _ fun a j => m a (.tail _ j))).elim
  exact ⟨.dne (Classical.choice (refute k))⟩

end Hstar.Membership.Henkin
