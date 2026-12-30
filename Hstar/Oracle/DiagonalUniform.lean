module

public import Hstar.Oracle.DiagonalPointwise
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Finite point selectors need not admit a finite equality test

For any sequence of completed programs, a carrier of finite points
with individual finite selectors defeats every proposed equality test
in the sequence. The construction chooses one length per program.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

namespace Rows
open ClosedLambda PartrecCompiler
local notation "ap" => Behavior.app
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => Behavior.falseSelector
local notation "idB" => (Algebra.denote Term.identity : Behavior)

/-- The constant true stream, and finite alternatives ending in false. -/
def step := ap Cuts.push K
def limit := Behavior.fixed step
def alt : ℕ → Behavior
  | 0 => ap (ap Cuts.push F) ⊥
  | n + 1 => ap step (alt n)

private theorem limit_at (n : ℕ) : ap limit (num n) = K := by
  induction n with
  | zero =>
    rw [limit,Behavior.fixed_unfold,step,Cuts.push_apply]
    exact Behavior.k_apply _ _
  | succ n ih =>
    rw [limit,Behavior.fixed_unfold,step,Cuts.push_apply,num_succ_apply]
    exact ih

private theorem alt_at (n : ℕ) : ap (alt n) (num n) = F := by
  induction n with
  | zero =>
    rw [alt,Cuts.push_apply]
    exact Behavior.k_apply _ _
  | succ n ih =>
    rw [alt,step,Cuts.push_apply,num_succ_apply]
    exact ih

private theorem below (n : ℕ) : Behavior.unfold step n ≤ alt n := by
  induction n with
  | zero => exact _root_.bot_le
  | succ n ih => exact Behavior.app_mono le_rfl ih

/-- A single observation cannot see the limit while missing every variant. -/
private theorem cover (r : Completion) (h : ∀ n, app r (embed (alt n)) = BOT) :
    app r (embed limit) = BOT := by
  refine le_antisymm ?_ (embed_bot_le _)
  rw [app_left]
  refine iSup_le fun b => (embed_le_iff _ _).mpr ?_
  apply (PlotkinFlat.app_fixed_le_iff _ step _).mpr
  intro n
  exact (embed_le_iff _ _).mp ((embed_app_le b.property
    ((embed_le_iff _ _).mpr (below n))).trans_eq (h n))

abbrev tags := DiscreteTestable.nat

def point (i n : ℕ) (a : Bool) :=
  Algebra.pair (tags.encode i) (if a then limit else alt n)

/-- Check the row tag, then read the bit at the chosen position. -/
private def test (i n : ℕ) (a : Bool) : Behavior :=
  lam1 (cst (ap tags.eq (tags.encode i)) ⋆ (v0 ⋆ cst K) ⋆
    (v0 ⋆ cst F ⋆ cst (num n) ⋆ cst (if a then idB else ⊥) ⋆ cst (if a then ⊥ else idB)))

private theorem test_at (i j m n : ℕ) (a b : Bool) :
    ap (test i m a) (point j n b) =
      ap (ap (ap tags.eq (tags.encode i)) (tags.encode j))
        (ap (ap (ap (if b then limit else alt n) (num m))
          (if a then idB else ⊥)) (if a then ⊥ else idB)) := by
  have h (x : Behavior) : ap (test i m a) x =
      ap (ap (ap tags.eq (tags.encode i)) (ap x K))
        (ap (ap (ap (ap x F) (num m)) (if a then idB else ⊥)) (if a then ⊥ else idB)) := by
    unfold test
    beta
  rw [h,point,Behavior.pair_k_apply,Behavior.pair_false_apply]

private theorem test_eq (k : ℕ → ℕ) (i j : ℕ) (a b : Bool) :
    ap (test i (k i) a) (point j (k j) b) = if i = j ∧ a = b then idB else ⊥ := by
  rw [test_at,tags.eq_encode]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,Behavior.identity_apply]
    cases a <;> cases b <;> simp [limit_at,alt_at,Behavior.k_apply,Behavior.falseSelector_apply]
  rw [ite_eq_right e,Behavior.bot_apply,ite_eq_right (fun d => e d.1)]

def carrier (k : ℕ → ℕ) (x : Completion) :=
  ∃ i b, x = embed (point i (k i) b)

theorem named (k : ℕ → ℕ) {x} (h : carrier k x) : ∃ t, value t = x := by
  rcases h with ⟨i,a,rfl⟩
  exact ⟨termOf (point i (k i) a),by rw [value,denote_termOf]⟩

theorem selectors (k : ℕ → ℕ) : FiniteSelectors (carrier k) := by
  rintro _ ⟨i,a,rfl⟩
  refine ⟨termOf (test i (k i) a),?_,?_⟩
  · rw [value,denote_termOf,app_embed,test_eq,ite_eq_left ⟨rfl,rfl⟩]
  rintro _ ⟨j,b,rfl⟩ h
  rw [value,denote_termOf,app_embed,test_eq,ite_eq_right]
  rintro ⟨rfl,rfl⟩
  exact h rfl

theorem distinct (i n : ℕ) :
    embed (point i n true) ≠ embed (point i n false) := by
  intro h
  have e := congrArg (ap (test i n true)) (embedding.injective h)
  rw [test_eq (fun _ => n),test_eq (fun _ => n),ite_eq_left ⟨rfl,rfl⟩,
    ite_eq_right (fun e => by cases e.2)] at e
  exact Plotkin.idB_ne_bot e

theorem length (s : Completion) (i : ℕ) :
    ∃ n, app (app s (embed (point i n true))) (embed (point i n false)) = BOT →
      app (app s (embed (point i n true))) (embed (point i n true)) = BOT := by
  let tag := embed (ap (Algebra.denote Term.pair) (tags.encode i))
  let f := comp (app s (embed (point i 0 true))) tag
  by_contra! h
  have e := cover f fun n => by
    simp only [f,comp_apply,tag,app_embed]
    exact (h n).1
  simp only [f,comp_apply,tag,app_embed] at e
  exact (h 0).2 e

end Rows

/-- No countable family of tests suffices for all carriers of finitely
named points with individual finite selectors. -/
theorem beyond_sequence (s : ℕ → Completion) :
    ∃ D, (∀ x, D x → ∃ t, value t = x) ∧ (∃ r, Certified D r) ∧ ∀ i, ¬ Detects D (s i) := by
  choose k h using fun i => Rows.length (s i) i
  refine ⟨Rows.carrier k,fun _ => Rows.named k,
    exists_iff_finite_selectors.mpr (Rows.selectors k),?_⟩
  intro i d
  have a : Rows.carrier k (embed (Rows.point i (k i) true)) := ⟨i,true,rfl⟩
  have b : Rows.carrier k (embed (Rows.point i (k i) false)) := ⟨i,false,rfl⟩
  exact (d _ _ a a).mp (h i ((d _ _ a b).mpr (Rows.distinct i _))) rfl

end Hstar.Observation.Completion.Diagonal
