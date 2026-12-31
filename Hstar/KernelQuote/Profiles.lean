module

public import Hstar.KernelQuote.Row
public import Hstar.KernelQuote.Verifier
import Hstar.Oracle.CompletedLimits

/-! # Representing a family of observations as a program -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app
open PartrecCompiler
local infixl:70 " ▹ " => Term.app
open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom
open Observation.Completion (embed embed_bot_le)
open ExprQuotient (denote matchTerm)
open Observation (Completion)

/-! ## Normalize a successful observation to the first projection -/

/-- Success is normalized to the first projection. Failure is divergence. -/
def Marks (P : Prop) (b : Behavior) := (P → b = val .k) ∧ (¬P → b = ⊥)

theorem normalized_machine {R : ℕ → Prop} (h : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ n, Marks (R n) (compile c ◇ num n) := by
  unfold REPred at h
  obtain ⟨c,e⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (h.map (Computable.const (0 : ℕ)).to₂))
  refine ⟨c,fun n => ?_⟩
  rw [compile_spec]
  constructor
  · intro h
    have a : c.eval n = Part.some 0 := by
      rw [e]
      exact Part.ext fun y => by simp [h,eq_comm]
    rw [a,natCode_val_some]
    rfl
  intro h
  apply natCode.val_of_not_dom
  rw [e]
  simp [Part.dom_iff_mem,h]

theorem marker {α : Type} (c : Codec α) {P : α → Prop} (h : EnumerableOn c.term P) :
    ∃ f : Term, ∀ x, Marks (P x) (val f ◇ val (c.term x)) := by
  obtain ⟨R,r,k⟩ := h
  obtain ⟨m,e⟩ := normalized_machine r
  refine ⟨(termOf (compile m)).comp (termOf Numbering.read),fun x => ?_⟩
  rw [comp_apply,denote_termOf,denote_termOf,← k]
  change Marks _ (compile m ◇ (Numbering.read ◇ quoteTree (c.put x)))
  rw [Numbering.read_tree]
  exact e _

/-! ## A finite collector for all positive answers -/

def keep (f : Term) : Term := Expr.closeFin
  (.const f ⋆ v1 ⋆ v0 ⋆ v0 ⋆ .const .bottom).bindFin.bindFin

theorem keep_apply (f : Term) (x w : Behavior) :
    val (keep f) ◇ x ◇ w = val f ◇ x ◇ w ◇ w ◇ val BOT := by
  simp only [keep, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem collect (f x : Term) (P : QuotedTree → Prop)
    (m : ∀ t, Marks (P t) (val f ◇ val x ◇ quoteTree t)) :
    embed (val (search (keep f) ▹ x)) = row P := by
  rw [app_value,search,comp_apply]
  have key (t : QuotedTree) (h : P t) :
      embed (val (keep f) ◇ val x ◇ quoteTree t) = denote t := by
    rw [keep_apply,(m t).1 h,k_apply]
    rfl
  apply le_antisymm
  · rw [Generate.all_le]
    intro t
    by_cases h : P t
    · rw [key t h]
      exact (member P t).mpr h
    rw [keep_apply,(m t).2 h,bot_apply,bot_apply,bottom_embed]
    exact bot_le
  rw [row_le]
  intro t ht
  rw [← key t ht]
  exact (Generate.all_le _ _).mp le_rfl t

/-! ## The coarsest information order preserving given positive tests -/

section
variable {α β : Type} (labels : Codec β) (R : α → β → Prop)

/-- An input is represented by all the tests on which it succeeds. -/
def profile (x : α) : Completion := row fun t => ∃ y, labels.put y = t ∧ R x y

theorem profile_le (x y : α) :
    profile labels R x ≤ profile labels R y ↔ ∀ t, R x t → R y t := by
  rw [profile,profile,inclusion]
  constructor
  · intro h t k
    obtain ⟨u,e,p⟩ := h _ ⟨t,rfl,k⟩
    rwa [labels.injective e] at p
  rintro h _ ⟨t,rfl,k⟩
  exact ⟨t,rfl,h t k⟩

theorem profile_eq (x y : α) :
    profile labels R x = profile labels R y ↔ ∀ t, R x t ↔ R y t := by
  rw [le_antisymm_iff,profile_le,profile_le]
  exact ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem profile_finite (inputs : Codec α) (h : Effective inputs labels R) :
    ∃ f : Term, ∀ x, embed (val (f ▹ inputs.term x)) = profile labels R x := by
  obtain ⟨m,e⟩ := marker (requests inputs) h
  refine ⟨search (keep (curry m)),fun x => collect _ _ _ (fun t => ?_)⟩
  rw [curry_apply]
  exact e (x,t)

theorem profile_test {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    {x : α} {p : Term} (h : embed (val p) = profile labels R x) (t : β) :
    Proves s (.nle (matchTerm (labels.put t) ▹ p) BOT) ↔ R x t := by
  refine (derive_member i j _ h).trans ⟨?_,fun k => ⟨t,rfl,k⟩⟩
  rintro ⟨u,e,k⟩
  rwa [labels.injective e] at k

/-- Tests may all be different programs. Even unproved semantic inequalities constrain them. -/
theorem coarsest {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (q : α → Term) (d : β → Term)
    (h : ∀ x t, Proves s (.nle (d t ▹ q x) BOT) ↔ R x t)
    {x y : α} (e : val (q x) ≤ val (q y)) :
    profile labels R x ≤ profile labels R y := by
  rw [profile_le]
  intro t k
  have a := (h x t).mpr k
  rw [← h, Head.exact i j, app_value]
  rw [Head.exact i j, app_value] at a
  exact fun b => a (le_bot_iff.mp ((app_mono (le_refl (val (d t))) e).trans b.le))
end

/-! ## A context acts on the representation by ordinary application -/

variable {α β : Type} (letters : Codec β) (R : α → List β → Prop)

theorem list_head (a : β) (w : List β) :
    letters.list.put (a :: w) = QuotedTree.node (letters.put a) (letters.list.put w) := rfl

/-- Supplying BOT and a letter test consumes one constructor around the hole. -/
theorem derivative {a : β} {x y : α} (h : ∀ w, R x (a :: w) ↔ R y w) :
    after (letters.put a) (profile letters.list R x) = profile letters.list R y := by
  rw [profile,after_row,profile,same]
  intro t
  constructor
  · rintro ⟨w,e,k⟩
    rcases w with _ | ⟨b,w⟩
    · contradiction
    rw [list_head] at e
    obtain ⟨e,l⟩ := QuotedTree.node.inj e
    cases letters.injective e
    exact ⟨w,l,(h w).mp k⟩
  rintro ⟨w,rfl,k⟩
  exact ⟨a :: w,rfl,(h w).mpr k⟩

theorem advance_profile {a : β} {x y : α} {p : Term}
    (h : ∀ w, R x (a :: w) ↔ R y w) (e : embed (val p) = profile letters.list R x) :
    embed (val (advance (letters.put a) p)) = profile letters.list R y := by
  rw [advance_value,e,derivative letters R h]

theorem derivative_mono (a : QuotedTree) {x y : Completion} (h : x ≤ y) :
    after a x ≤ after a y := by
  unfold after
  exact Observation.Completion.app_mono (Observation.Completion.app_mono h le_rfl) le_rfl

end Hstar.KernelQuote
