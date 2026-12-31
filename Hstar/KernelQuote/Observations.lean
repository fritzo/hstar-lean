module

public import Hstar.KernelQuote.Codec
public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.Convergence
import Hstar.KernelQuote.Numbering
import Hstar.KernelQuote.Search

/-! # An exact criterion for compiling positive observations of a quotation -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

open PartrecCompiler

variable {α : Type}

/-- The numbered inputs are the original finite programs. Off-image behavior is free. -/
def EnumerableOn (q : α → Term) (P : α → Prop) : Prop :=
  ∃ R : ℕ → Prop, REPred R ∧ ∀ x, R (encodeTerm (q x)) ↔ P x

/-- One uniform finite observer must work in every sound extension. -/
def Observable (q : α → Term) (P : α → Prop) : Prop :=
  ∃ f : Term, ∀ {s : Bundle}, Head.rules ⊆ s → Certified s →
    ∀ x, Proves s (.nle (f ▹ q x) BOT) ↔ P x

theorem has_machine {R : ℕ → Prop} (h : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ n, (c.eval n).Dom ↔ R n := by
  unfold REPred at h
  obtain ⟨c,e⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (h.map (Computable.const (0 : ℕ)).to₂))
  refine ⟨c,fun n => ?_⟩
  rw [e]
  simp [Part.dom_iff_mem]

theorem compiled_live (c : Nat.Partrec.Code) (n : ℕ) :
    compile c ◇ num n ≠ ⊥ ↔ (c.eval n).Dom := by
  rw [compile_spec]
  refine ⟨fun h => by_contra fun j => h (natCode.val_of_not_dom j),num_val_ne_bot⟩

theorem compile_observation (c : Codec α) (P : α → Prop) :
    EnumerableOn c.term P → Observable c.term P := by
  rintro ⟨R,h,k⟩
  obtain ⟨m,e⟩ := has_machine h
  refine ⟨(termOf (compile m)).comp (termOf Numbering.read), fun i j x => ?_⟩
  rw [Head.exact i j,app_value,comp_apply,denote_termOf,denote_termOf]
  change compile m ◇ (Numbering.read ◇ quoteTree (c.put x)) ≠ ⊥ ↔ _
  rw [Numbering.read_tree,compiled_live,e]
  exact k x

theorem observable_re {q : α → Term} {P : α → Prop} :
    Observable q P → EnumerableOn q P := by
  rintro ⟨f,h⟩
  let pre := fun n => Nat.pair (encodeTerm f) n + 3
  have hp : Primrec pre :=
    Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const _) Primrec.id) (Primrec.const 3)
  refine ⟨fun n => ConvergesCode (pre n), ?_, fun x => ?_⟩
  · exact (show Partrec _ from convergence_re).comp hp.to_comp
  rw [← h (s := Head.rules) (fun _ a => a) Head.certified, Head.computes
    (s := Head.rules) (fun _ a => a) Head.certified]
  constructor
  · rintro ⟨t,e,k⟩
    have d : t = f ▹ q x := encodeTerm_injective e
    rwa [d] at k
  intro k
  exact ⟨_,rfl,k⟩

theorem observable_iff (c : Codec α) (P : α → Prop) :
    Observable c.term P ↔ EnumerableOn c.term P :=
  ⟨observable_re,compile_observation c P⟩

end Hstar.KernelQuote
