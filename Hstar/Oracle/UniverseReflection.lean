module

public import Hstar.Oracle.RowSelection
public import Hstar.Oracle.UniverseRestriction
import Hstar.Oracle.LevelRestriction
public import Hstar.Oracle.UniverseSource
import Hstar.Oracle.MembershipSound
public import Hstar.Oracle.CofinalUniverse

/-! # Reflect any given deduction into a smaller universe

The quantifier over proofs is external. Each conclusion is an ordinary
membership sentence and needs no satisfaction predicate in the model.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
variable {α : Type} {e : Rel α} {ok : Rel α → Prop} {U : α}
variable {p q : Sentence} {n : Nat}

theorem above_iff (e : Rel α) (p : Sentence) :
    holds e (above p) ↔ ∃ u, passes e u ∧ holds (part e u) p :=
  exists_congr fun _ => and_congr (universe_iff ..) (within_part ..)

theorem tower_next (h : holds e (tower (n + 1))) :
    ∃ u, passes e u ∧ holds (part e u) (tower n) := by
  cases n with
  | zero =>
    obtain ⟨u,g⟩ := h
    exact ⟨u,(universe_iff ..).mp g,fun _ => rfl⟩
  | succ n => exact (above_iff ..).mp h

/-- In every qualifying universe, every source consequence holds. -/
def reflectsProof (q p : Sentence) :=
  Formula.all (.imp universeAt (.imp (within q) (within p)))

theorem reflection (d : Derivation q p) (h : SelectionLaws e ok) :
    holds e (reflectsProof q p) := by
  intro u i j
  exact (within_part ..).mpr (d.valid (inner_zfc h ((universe_iff ..).mp i))
    ((within_part ..).mp j))

theorem higher (d : Derivation (tower n) p) (h : SelectionLaws e ok)
    (k : holds e (tower (n + 1))) : holds e (above p) := by
  obtain ⟨u,i,j⟩ := tower_next k
  exact (above_iff ..).mpr ⟨u,i,d.valid (inner_zfc h i) j⟩

theorem around (h : holds e cofinal) (x : α) (n : Nat) :
    ∃ u, e x u ∧ Trail e (passes e) n u := by
  have k := (cofinal_iff e).mp h
  induction n with
  | zero => exact k x
  | succ n ih =>
    obtain ⟨u,j,g⟩ := ih
    obtain ⟨v,l,m⟩ := k u
    exact ⟨v,m.1.transitive u l x j,m,u,l,g⟩

/-- The universe satisfying the theorem can be chosen above any parameter. -/
def everywhere (p : Sentence) : Sentence :=
  Formula.all (.ex (.and (.mem 1 0) ((Formula.and universeAt (within p)).rename (fun _ => 0))))

theorem everywhere_iff (e : Rel α) (p : Sentence) :
    holds e (everywhere p) ↔ ∀ x, ∃ u, e x u ∧ passes e u ∧ holds (part e u) p := by
  refine forall_congr' fun x => exists_congr fun u => and_congr Iff.rfl ?_
  rw [Source.rename_truth]
  have k : (Fin.cases u (Fin.cases x Fin.elim0) ∘ (fun _ : Fin 1 => (0 : Fin 2))) =
      Fin.cases u Fin.elim0 := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [k]
  exact and_congr (universe_iff ..) (within_part ..)

theorem cofinal_reflection (d : Derivation (tower n) p) (h : SelectionLaws e ok)
    (k : holds e cofinal) : holds e (everywhere p) := by
  apply (everywhere_iff ..).mpr
  intro x
  obtain ⟨u,i,t⟩ := around k x n
  have g : passes e u := by
    cases n with
    | zero => exact t
    | succ n => exact t.1
  refine ⟨u,i,g,d.valid (inner_zfc h g) ?_⟩
  cases n with
  | zero => exact fun _ => rfl
  | succ n =>
    obtain ⟨_,y,j,m⟩ := t
    have l : TransitiveAt e u := g.1.transitive
    exact (l.trail j m).towerOf

end Hstar.Membership.Hierarchy
