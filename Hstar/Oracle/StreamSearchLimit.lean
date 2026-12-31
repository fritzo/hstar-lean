module

public import Hstar.Oracle.StreamArrow
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.StreamDiagonal
public import Hstar.Oracle.ComparisonSearch
import Hstar.Oracle.WitnessSearch

/-! # A universal property with no sound and complete local search, even with witnesses -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
open StreamOrder MeasureTheory
open PartrecCompiler (num)

open Dependent
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)

/-- Existential verification, with no computability hypothesis on witnesses. -/
def Positive (D : Completion → Prop) : Prop :=
  ∃ Q, Local Q ∧ ∀ x, D x ↔ ∃ y, Q (pair x y)

theorem Local.positive {Q : Completion → Prop} (i : Local Q) : Positive Q := by
  refine ⟨_,i.pre hd, fun x => ?_⟩
  simp only [hd_pair,exists_const]

theorem Positive.pre {D : Completion → Prop} (i : Positive D) (f : Completion) :
    Positive (fun x => D (f •ₐ x)) := by
  obtain ⟨Q,j,e⟩ := i
  refine ⟨_,j.pre (push (f ○ hd) tl),fun x => ?_⟩
  simp only [push_at,comp_apply,hd_pair,tl_pair,e]

theorem impossible {R : Completion → Prop} (i : R I) (b : ¬ R BOT) :
    ¬ Positive (Baire.arrow R) := by
  obtain ⟨U,good,bad⟩ := diagonal
  obtain ⟨q,h⟩ := Baire.lower num_separated i b good
  intro v
  obtain ⟨Q,j,k⟩ := v.pre q
  exact bad (project j fun s x hx => (h s x hx).trans (k x))

/-- Missing a true instance is unavoidable for any sound search of this form. -/
theorem misses {ι : Type} [Countable ι] {R : Completion → Prop}
    (i : R I) (b : ¬ R BOT) (V : ι → Completion → Prop)
    (locality : ∀ t, Local (V t))
    (sound : ∀ t f y, V t (pair f y) → Baire.arrow R f) :
    ∃ f, Baire.arrow R f ∧ ∀ t y, ¬ V t (pair f y) := by
  by_contra! h
  apply impossible i b
  refine ⟨_,search locality,fun f => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨t,y,v⟩ := h f m
    exact ⟨y,t,v⟩
  rintro ⟨y,t,v⟩
  exact sound t f y v

end Hstar.Observation.Completion.Discovery
