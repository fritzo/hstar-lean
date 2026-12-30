module

public import Hstar.Oracle.MembershipZFC

/-! # Relativizing membership formulas to the sets of a class model

The two syntaxes coincide. Restricting all quantifiers to sets gives
an interpretation in every model of the finite class presentation.
-/

@[expose] public section
namespace Hstar.Membership
open Classes
universe u
variable {α : Type u} {n : Nat}

def Formula.restrict {n} : Formula n → Formula n
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .neg p => .neg p.restrict
  | .and p q => .and p.restrict q.restrict
  | .or p q => .or p.restrict q.restrict
  | .iff p q => .iff p.restrict q.restrict
  | .imp p q => .imp p.restrict q.restrict
  | .all p => allSets p.restrict
  | .ex p => someSet p.restrict

theorem Formula.restriction (p : Formula n) (r : α → α → Prop) (v : Fin n → Sets r) :
    p.restrict.trueAt r (Subtype.val ∘ v) ↔ p.trueAt (belongs r) v := by
  have e {m} (w : Fin m → Sets r) (a : Sets r) :
      Subtype.val ∘ Fin.cases a w = Fin.cases a.val (Subtype.val ∘ w) := by
    funext j
    cases j using Fin.cases <;> rfl
  induction p with
  | eq => exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem => rfl
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | imp _ _ ih jh => exact imp_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | all p ih =>
    change (∀ x, IsSet r x → p.restrict.trueAt r (Fin.cases x (Subtype.val ∘ v))) ↔
      ∀ x, p.trueAt (belongs r) (Fin.cases x v)
    constructor
    · exact fun h x => (ih _).mp (by rw [e]; exact h x.1 x.2)
    intro h x k
    have i := (ih _).mpr (h ⟨x,k⟩)
    rw [e] at i
    exact i
  | ex p ih =>
    change (∃ x, IsSet r x ∧ p.restrict.trueAt r (Fin.cases x (Subtype.val ∘ v))) ↔
      ∃ x, p.trueAt (belongs r) (Fin.cases x v)
    constructor
    · rintro ⟨x,k,i⟩
      exact ⟨⟨x,k⟩,(ih _).mp (by rw [e]; exact i)⟩
    rintro ⟨x,k⟩
    have i := (ih _).mpr k
    rw [e] at i
    exact ⟨x.1,x.2,i⟩

theorem restriction (p : Sentence) (r : α → α → Prop) :
    holds r p.restrict ↔ holds (belongs r) p := by
  have i := p.restriction r Fin.elim0
  rw [show (Subtype.val ∘ (Fin.elim0 : Fin 0 → Sets r)) = Fin.elim0 from
    funext fun j => j.elim0] at i
  exact i

/-- Semantic consequence for all standard instances of set theory.
It suffices to range over small structures for the countable compiler. -/
def Valid (p : Sentence) : Prop :=
  ∀ {β : Type} (e : β → β → Prop), ZFC e → holds e p

theorem Valid.relational {p : Sentence} (h : Valid p) {β : Type} (r : β → β → Prop)
    (m : models r Classes.relational) : holds r p.restrict :=
  (restriction p r).mpr (h _ (zfc m))

end Hstar.Membership
