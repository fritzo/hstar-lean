module

public import Hstar.Oracle.WorkRuleUpper
public import Hstar.Oracle.WorkAccessibility
import Hstar.Oracle.CompletedOrder

/-! # One fixed premise and one variable suffice for coanalytic completeness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open DataTerms (value)
local notation "x" => Expr.var (0 : ℕ)
local notation "c" => Expr.const (α := ℕ)
local infixl:70 " ▹ " => Expr.app

def premise (e : Behavior) : Atom := .le false (c projection ▹ x) (c (transfer e) ▹ x)
def checkRoot (n : ℕ) : Atom := .eq (x ▹ c (numTerm n)) (c Term.bottom)
def treeLaw (e : Behavior) (n : ℕ) : Law := ⟨[premise e],checkRoot n⟩

theorem premise_at (e : Behavior) (σ : ℕ → Completion) :
    (premise e).meaning σ ↔ app (value projection) (σ 0) ≤ app (value (transfer e)) (σ 0) := by
  change app (app (Completion.embed (Algebra.denote Term.j)) _) (app (value (transfer e)) (σ 0)) =
    app (value (transfer e)) (σ 0) ↔ _
  rw [j_apply,sup_eq_right]
  rfl

theorem root_at (n : ℕ) (σ : ℕ → Completion) :
    (checkRoot n).meaning σ ↔ app (σ 0) (Completion.embed (num n)) = Completion.embed (⊥ : Behavior) := by
  change app (σ 0) (value (numTerm n)) = value .bottom ↔ _
  rw [DataTerms.value_bot,value,denote_numTerm]

theorem treeLaw_iff {e : Behavior} {r : ℕ → ℕ → Prop} (h : Trees.ComputesChild e r) (n : ℕ) :
    (treeLaw e n).valid ↔ Acc r n := by
  rw [← accessibility h]
  change (∀ σ, (premise e).meaning σ → (checkRoot n).meaning σ) ↔ _
  simp only [premise_at,root_at]
  exact ⟨fun k y => k (fun _ => y),fun k σ => k (σ 0)⟩

def listing (e : Behavior) : Presentation (treeLaw e) where
  input _ := premise e
  active _ := (0 : ℕ) = 0
  selects := Primrec.eq.comp (Primrec.const _) (Primrec.const _)
  lists := by intro n a; simp [treeLaw,eq_comm]
  premises := fixed _
  conclusion := by
    refine ⟨Primrec.const _,?_,Primrec.const _⟩
    exact primrec_appIndex.comp (Primrec.const (encodeTerm (.app .s (slot 0))))
      (primrec_appIndex.comp (Primrec.const (encodeTerm .k)) primrec_encodeNum)

def Complete (p : ℕ → Prop) :=
  Coanalytic p ∧ ∀ q : ℕ → Prop, Coanalytic q → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, p (f n) ↔ q n

theorem hard :
    ∃ e : Behavior, Complete (fun n => (treeLaw e n).valid) := by
  obtain ⟨edge,root,he,hr,ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e,k⟩ := Trees.exists_computesChild he.to_comp
  refine ⟨e,upper (listing e),?_⟩
  intro q h
  obtain ⟨f,hf,w⟩ := coanalytic_reduces_to_tableIndex h
  exact ⟨root ∘ f,hr.comp hf,fun n => (treeLaw_iff k _).trans ((ha _).symm.trans (w n))⟩

theorem hard_certificate :
    ∃ e : Behavior, Complete (fun n => (treeLaw e n).certificate.True) := by
  obtain ⟨e,h⟩ := hard
  exact ⟨e,by simpa only [Law.exact_meaning] using h⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
