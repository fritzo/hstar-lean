module

public import Hstar.Oracle.WitnessRule
import Hstar.Oracle.CompletedOrder

/-! # A unary proof key for the existence of a solution with one parameter -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work.Witness
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity

open Flat
open Delta (code)
open Formal (first)
open Seeded.Clauses (dot)
open Shallow.Basis (hd_pair)
open Spell (atom)

def body (a b : Term) : Expr ℕ :=
  .app (.const Cover.key)
    (Raw.atom (dot (.app (.const a) (.var 0)) (.const first)) (dot (.const b) (.const first)))

def key (a b : Term) := Alias.name1 (body a b)
def has (a b f : Term) := proves (key a b ▹ f)

theorem expand (a b f : Term) :
    code (key a b ▹ f) =
      code (Cover.key ▹ atom ((a ▹ f) ◆ first) (b ◆ first)) :=
  Alias.convert false (body a b) (fun _ => f)

theorem instance_at {s : Bundle} {a b f w : Term} (h : Supports s)
    (i : Proves s (.eq (a ▹ f ▹ w) (b ▹ w))) : Proves s (has a b f) :=
  .yes (introduce h i) (.symm (h.beta (expand a b f)))

theorem root_read (a b : Term) :
    (root a b).True ↔ ∃ w, value a •ₐ w = value b •ₐ w := by
  rw [root,Cover.read,Cover.property,atom_value]
  simp only [holds_atom,value_comp,comp_apply,first_value,hd_pair]
  exact ⟨fun h => h.2 (value I),fun h => ⟨(Form.atom _ _).all,fun _ => h⟩⟩

theorem read (a b f : Term) :
    (has a b f).True ↔ ∃ w, value a •ₐ value f •ₐ w = value b •ₐ w := by
  have e := (equations (List.Subset.refl (core false)) (expand a b f)).sound (core_certified false)
  have v : (has a b f).True ↔ (root (a ▹ f) b).True := by
    change value (key a b ▹ f) = _ at e
    change Flat.Exchange.meaning (value (key a b ▹ f)) ↔ _
    rw [e]
    rfl
  rw [v,root_read,value_app]

def row (a b : Term) : Family :=
  two fun f w => ⟨[.eq (a ▹ f ▹ w) (b ▹ w)],has a b f⟩

theorem sound (a b : Term) : Certified [row a b] := by
  apply certified_cons _ nil
  intro σ h
  apply (read a b (σ 0)).mpr
  refine ⟨value (σ 1),?_⟩
  have e : value (a ▹ σ 0 ▹ σ 1) = value (b ▹ σ 1) := h
  rwa [value_app,value_app,value_app] at e

end Hstar.Observation.Completion.Reflection.Work.Witness
