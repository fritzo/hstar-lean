module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WorkRuleTruth
public import Hstar.Projection.Logic
public import Hstar.Projection.Translation
import Hstar.Projection.Certificates
import Hstar.Projection.Export

/-! # Parity and descent for the square root of two

The local obligations compare guarded observations. The descent certificate
quantifies over arbitrary programs and uses no arithmetic equality test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.Descent
open Reflection Work Signed Unified
open Native (Law Atom interpret reading)
open DataTerms (value value_comp value_app)
open ScottData (vi vk vc vb)
open Cut (numeral)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local infixl:70 " •ₐ " => app
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)

def twice := Compact.twice
def odd := Term.inr ◆ twice

/-- Compare two rows on a rectangular subdomain. -/
def grid (a b : Term) (f : E) : E :=
  let restrict := Seeded.Clauses.dot (c (pre b)) (Seeded.Clauses.dot f (c a))
  .app (c numbers) (Seeded.Clauses.dot (c numbers) restrict)

def whole (f : E) := Expr.app (c numbers) (Seeded.Clauses.dot (c numbers) f)

def splitLaw : Law :=
  ⟨[.eq (grid odd I (v 0)) (grid odd I (v 1)),
    .eq (grid twice twice (v 0)) (grid twice twice (v 1)),
    .eq (grid twice odd (v 0)) (whole (v 0)),
    .eq (grid twice odd (v 1)) (whole (v 1))],
   .eq (whole (v 0)) (whole (v 1))⟩

def atPoint (f : Completion) (m n : ℕ) := f •ₐ numeral m •ₐ numeral n

theorem compare (σ : ℕ → Completion) (a b : Term) (f : E) (u w : ℕ → ℕ)
    (ha : ∀ m, value a •ₐ numeral m = numeral (u m))
    (hb : ∀ n, value b •ₐ numeral n = numeral (w n)) :
    interpret σ (grid a b f) =
      value numbers •ₐ comp (value numbers) (comp (value (pre b)) (comp (interpret σ f) (value a))) ∧
    ∀ m n, atPoint (comp (value (pre b)) (comp (interpret σ f) (value a))) m n =
      atPoint (interpret σ f) (u m) (w n) := by
  refine ⟨rfl,fun m n => ?_⟩
  rw [atPoint,atPoint,comp_apply,comp_apply,ha,pre,value_app,value_app,vc,vb,hb]

theorem square_iff (f g : Completion) :
    value numbers •ₐ comp (value numbers) f = value numbers •ₐ comp (value numbers) g ↔
    ∀ m n, atPoint f m n = atPoint g m n := by
  simp only [numbers_iff,comp_apply,atPoint]

theorem coordinates (σ : ℕ → Completion) (f : E) :
    (∀ m n, atPoint (comp (value (pre I)) (comp (interpret σ f) (value odd))) m n =
      atPoint (interpret σ f) (2*m+1) n) ∧
    (∀ m n, atPoint (comp (value (pre twice)) (comp (interpret σ f) (value twice))) m n =
      atPoint (interpret σ f) (2*m) (2*n)) ∧
    (∀ m n, atPoint (comp (value (pre odd)) (comp (interpret σ f) (value twice))) m n =
      atPoint (interpret σ f) (2*m) (2*n+1)) := by
  have a (m : ℕ) : value twice •ₐ numeral m = numeral (2*m) := Compact.read_twice m
  have b (m : ℕ) : value odd •ₐ numeral m = numeral (2*m+1) := by
    rw [odd,value_comp,comp_apply,a,succ_at]
  exact ⟨(compare σ _ _ f _ id b (fun _ => vi _)).2,
    (compare σ _ _ f _ _ a a).2,(compare σ _ _ f _ _ a b).2⟩

theorem cases_iff (σ : ℕ → Completion) :
    splitLaw.inputs.Forall (Atom.meaning σ) ↔
      (∀ m n, atPoint (σ 0) (2*m+1) n = atPoint (σ 1) (2*m+1) n) ∧
      (∀ m n, atPoint (σ 0) (2*m) (2*n) = atPoint (σ 1) (2*m) (2*n)) ∧
      (∀ m n, atPoint (σ 0) (2*m) (2*n+1) = atPoint (σ 0) m n) ∧
      (∀ m n, atPoint (σ 1) (2*m) (2*n+1) = atPoint (σ 1) m n) := by
  let rect (a b : Term) (f : Completion) := comp (value (pre b)) (comp f (value a))
  let test (f : Completion) := value numbers •ₐ comp (value numbers) f
  change (test (rect odd I (σ 0)) = test (rect odd I (σ 1)) ∧
    test (rect twice twice (σ 0)) = test (rect twice twice (σ 1)) ∧
    test (rect twice odd (σ 0)) = test (σ 0) ∧ test (rect twice odd (σ 1)) = test (σ 1)) ↔ _
  have h := coordinates σ (v 0)
  have k := coordinates σ (v 1)
  simp only [interpret] at h k
  simp only [test,rect,square_iff,h.1,h.2.1,h.2.2,k.1,k.2.1,k.2.2]

theorem sound : splitLaw.valid := by
  intro σ h
  obtain ⟨a,b,l,r⟩ := (cases_iff σ).mp h
  apply (square_iff (σ 0) (σ 1)).mpr
  intro m n
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases i : m % 2 = 1
    · rw [show m = 2*(m/2)+1 by omega]
      exact a _ _
    rw [show m = 2*(m/2) by omega]
    by_cases j : n % 2 = 1
    · rw [show n = 2*(n/2)+1 by omega,l,r]
      exact ih _ (by omega) _
    rw [show n = 2*(n/2) by omega]
    exact b _ _


def inputs : ℕ → Term
  | 0 => irrational.lhs
  | _ => irrational.rhs

theorem read_test (m n : ℕ) :
    atPoint (value (inputs 0)) m n =
      if m*m = 2*((n+1)*(n+1)) then value K else value (K ▹ I) := by
  change value (pre Compact.doubled ◆ Compact.same ◆ Compact.diagonal) •ₐ numeral m •ₐ numeral n = _
  rw [value_comp,value_comp,comp_apply,comp_apply,Compact.read_diagonal,pre,value_app,value_app,
    vc,vb,Compact.read_doubled,Compact.same_eq,read_same]

theorem constant (m n : ℕ) : atPoint (value (inputs 1)) m n = value (K ▹ I) := by
  change value (K ▹ (K ▹ (K ▹ I))) •ₐ _ •ₐ _ = _
  rw [value_app,vk,value_app,vk]

theorem odd_square (m n : ℕ) : (2*m+1)*(2*m+1) ≠ 2*n := by
  intro h
  have k := congrArg (· % 2) h
  simp [Nat.mul_mod,Nat.add_mod] at k

theorem parity : splitLaw.inputs.Forall (Atom.meaning (value ∘ inputs)) := by
  rw [cases_iff]
  simp only [Function.comp_apply,read_test,constant]
  refine ⟨fun m n => ite_eq_right (odd_square _ _),fun m n => ite_eq_right ?_,fun m n => ?_,fun _ _ => trivial⟩
  · intro h
    have i : (2*n+1)*(2*n+1) = 2*(m*m) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← h]
      ac_rfl
    exact odd_square _ _ i
  have k : ((2*m)*(2*m) = 2*((2*n+1+1)*(2*n+1+1))) ↔ m*m = 2*((n+1)*(n+1)) := by
    rw [show 2*n+1+1 = 2*(n+1) by omega,
      show 2*m*(2*m) = (2*2)*(m*m) by ac_rfl,
      show 2*(2*(n+1)*(2*(n+1))) = (2*2)*(2*((n+1)*(n+1))) by ac_rfl]
    exact ⟨Nat.eq_of_mul_eq_mul_left (by decide),congrArg _⟩
  simp only [k]

theorem apply_split (σ : ℕ → Completion) (h : splitLaw.inputs.Forall (Atom.meaning σ)) :
    ∀ m n, atPoint (σ 0) m n = atPoint (σ 1) m n :=
  (square_iff (σ 0) (σ 1)).mp (sound σ h)

theorem local_valid : Valid (value irrational.project) := by
  apply (on_numbers (inputs 0) (inputs 1)).mpr
  exact apply_split (value ∘ inputs) parity

theorem unchangedIn {s : Bundle} (inc : core true ⊆ s) (a b t : Term) :
    Proves s (.eq (pre b ◆ (K ▹ (K ▹ t)) ◆ a) (K ▹ (K ▹ t))) := by
  apply equations inc
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro x
  apply Audit.open_base.ext
  intro y
  simp only [pre,Audit.compose,Audit.act,Algebra.c_apply,Algebra.b_apply,Algebra.k_apply]

theorem reduceIn {s : Bundle} (inc : core true ⊆ s) (certificate : Proves s splitLaw.certificate)
    (localSteps : ∀ p ∈ (splitLaw.family inputs).inputs.take 3, Proves s p) :
    Proves s (.eq (irrational.inputs.close irrational.lhs) (irrational.inputs.close irrational.rhs)) := by
  have h : reading.Evidence s (splitLaw.family inputs) := by
    refine ⟨splitLaw.instantiate inc certificate inputs,linked_eq_of inc _ _,?_⟩
    intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact linked_eq_of inc _ _
    rcases List.mem_cons.mp i with rfl | i
    · exact linked_eq_of inc _ _
    rcases List.mem_cons.mp i with rfl | i
    · exact linked_eq_of inc _ _
    obtain rfl := List.mem_singleton.mp i
    exact linked_eq_of inc _ _
  exact Reading.apply_rule inc (List.Subset.refl _) h .forward (by
    intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact localSteps _ (.head _)
    rcases List.mem_cons.mp i with rfl | i
    · exact localSteps _ (.tail _ (.head _))
    rcases List.mem_cons.mp i with rfl | i
    · exact localSteps _ (.tail _ (.tail _ (.head _)))
    obtain rfl := List.mem_singleton.mp i
    exact .ap (.refl numbers) (.ap (.refl (.b ▹ numbers)) (unchangedIn inc twice odd (K ▹ I))))

theorem unchanged (a b t : Term) :
    Proves bundle (.eq (pre b ◆ (K ▹ (K ▹ t)) ◆ a) (K ▹ (K ▹ t))) := by
  exact unchangedIn core_in a b t

theorem reduce (certificate : Proves bundle splitLaw.certificate)
    (localSteps : ∀ p ∈ (splitLaw.family inputs).inputs.take 3, Proves bundle p) :
    Proves bundle (truth irrational.project) := by
  apply (native_eq _ _).mpr
  exact reduceIn core_in certificate localSteps

end Hstar.Observation.Completion.Projection.Descent
