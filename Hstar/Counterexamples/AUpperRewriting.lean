module

public import Hstar.DefinableClosure
public import Mathlib.Tactic.ToAdditive
import Hstar.A.Reduction

/-!
# Upper-bound word rewriting is sound but not confluent

These unary words describe an input y, top, and application of a
retraction r, a section s, or DIV (the greatest strict function).
For r ∘ s ≤ I, cancellation and weakening are sound upper bounds.
Including both kinds of rules allows distinct irreducible results y and
top. This refutes confluence of the full upper-bound system in C2.3; it
does not refute confluence of cancellation alone.
-/

@[expose] public section

namespace Hstar.AUpperRewriting

inductive Word where
  | input
  | top
  | retract : Word → Word
  | section : Word → Word
  | strict : Word → Word

open Observation (Behavior)
open Observation.Behavior

def Word.denote (r s y : Behavior) : Word → Behavior
  | .input => y
  | .top => ⊤
  | .retract w => app r (w.denote r s y)
  | .section w => app s (w.denote r s y)
  | .strict w => app div (w.denote r s y)

/-- Upper-bound rules, closed under every unary word context. -/
inductive Step : Word → Word → Prop where
  | cancel (w) : Step (.retract (.section w)) w
  | section_bound (w) : Step (.section w) .top
  | retract_bound (w) : Step (.retract w) (.strict w)
  | strict_top : Step (.strict .top) .top
  | under_retract {a b} : Step a b → Step (.retract a) (.retract b)
  | under_section {a b} : Step a b → Step (.section a) (.section b)
  | under_strict {a b} : Step a b → Step (.strict a) (.strict b)

theorem Step.sound {a b : Word} (h : Step a b) {r s : Behavior}
    (hadm : Algebra.Admissible r s) (y : Behavior) :
    a.denote r s y ≤ b.denote r s y := by
  induction h with
  | cancel w => exact (Algebra.admissible_iff r s).mp hadm _
  | section_bound w => exact _root_.le_top
  | retract_bound w => exact app_mono (aBind_upper_rules hadm y y y).2.2.1 le_rfl
  | strict_top => exact div_top.le
  | under_retract _ ih => exact app_mono le_rfl ih
  | under_section _ ih => exact app_mono le_rfl ih
  | under_strict _ ih => exact app_mono le_rfl ih

abbrev Steps := Relation.ReflTransGen Step

theorem steps_sound {a b : Word} (h : Steps a b) {r s : Behavior}
    (hadm : Algebra.Admissible r s) (y : Behavior) :
    a.denote r s y ≤ b.denote r s y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (h.sound hadm y)

theorem cancellation_fork :
    Steps (.retract (.section .input)) .input ∧
      Steps (.retract (.section .input)) .top := by
  refine ⟨.single (.cancel .input), ?_⟩
  exact ((Relation.ReflTransGen.single (.under_retract (.section_bound .input))).tail
    (.retract_bound .top)).tail .strict_top

theorem upper_rewriting_not_confluent : ¬ ∀ a b c : Word,
    Steps a b → Steps a c → ∃ d, Steps b d ∧ Steps c d := by
  intro h
  obtain ⟨d, hb, ht⟩ := h _ _ _ cancellation_fork.1 cancellation_fork.2
  have hb : d = .input := (Relation.reflTransGen_iff_eq
    (by intro b h; cases h)).mp hb
  have ht : d = .top := (Relation.reflTransGen_iff_eq
    (by intro b h; cases h)).mp ht
  cases hb.symm.trans ht

end Hstar.AUpperRewriting
