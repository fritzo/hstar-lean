module

public import Hstar.Oracle.ZeroCut
import Hstar.Oracle.CompletedOrder

/-! # First-order terms with a zero-fiber binder

Formulas use the convention that BOT means true. Only the zero fiber binds
a variable. The other constructors are variables, pure constants and application.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Cut

inductive Atom where
  | ident | join | zero | succ | add | mul | cast | test | row
  deriving DecidableEq

inductive Raw where
  | var (i : ℕ)
  | lit (a : Atom)
  | ap (f a : Raw)
  | bind (p : Raw)
  deriving DecidableEq

abbrev Store := ℕ → Completion

def cons (x : Completion) (ρ : Store) : Store
  | 0 => x
  | i+1 => ρ i

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

noncomputable def Atom.val : Atom → Behavior
  | .ident => Algebra.denote .identity
  | .join => Algebra.denote .j
  | .zero => PartrecCompiler.num 0
  | .succ => Algebra.denote .inr
  | .add => PartrecCompiler.addC
  | .mul => PartrecCompiler.mulC
  | .cast => DiscreteTestable.nat.cast
  | .test => DiscreteTestable.nat.test
  | .row => PartrecCompiler.eqC

namespace Raw

noncomputable def run (ρ : Store) : Raw → Completion
  | .var i => ρ i
  | .lit a => embed a.val
  | .ap f a => app (run ρ f) (run ρ a)
  | .bind p => cut fun x => run (cons x ρ) p

def up (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i + 1

def ren (r : ℕ → ℕ) : Raw → Raw
  | .var i => .var (r i)
  | .lit a => .lit a
  | .ap f a => .ap (ren r f) (ren r a)
  | .bind p => .bind (ren (up r) p)

def shift (t : Raw) := t.ren Nat.succ

theorem run_ren (t : Raw) (ρ : Store) (r : ℕ → ℕ) :
    run ρ (t.ren r) = run (ρ ∘ r) t := by
  have h (x : Completion) (σ : Store) (s : ℕ → ℕ) :
      cons x σ ∘ up s = cons x (σ ∘ s) := by
    funext i
    cases i <;> rfl
  induction t generalizing ρ r <;> simp only [ren, run, *]
  rfl

theorem run_shift (t : Raw) (x : Completion) (ρ : Store) :
    run (cons x ρ) t.shift = run ρ t := run_ren _ _ _

def neg (p : Raw) := bind p.shift
def both (p q : Raw) := ap (ap (lit .join) p) q
def imp (p q : Raw) := (both p q.neg).neg
def ann (p : Raw) := bind (ap (var 0) p.shift)
def le (p q : Raw) := ap q.ann p
def eq (p q : Raw) := both (p.le q) (q.le p)
def num (p : Raw) := both ((ap (lit .cast) p).eq p) ((ap (lit .test) p).eq (lit .ident))
def all (p : Raw) := bind p.neg
def allNat (p : Raw) := all ((var 0).num.imp p)
def collect (p : Raw) := bind (allNat ((p.ren (up Nat.succ)).imp (ap (var 1) (var 0))))

variable (ρ : Store) (p q : Raw)

theorem neg_iff : run ρ p.neg = BOT ↔ run ρ p ≠ BOT := by
  simp only [neg, run, run_shift, cut_const]

theorem both_iff : run ρ (p.both q) = BOT ↔ run ρ p = BOT ∧ run ρ q = BOT := by
  change app (app (embed (Algebra.denote Term.j)) _) _ = BOT ↔ _
  rw [j_apply]
  exact ⟨fun h => ⟨le_antisymm (le_sup_left.trans_eq h) (embed_bot_le _),
    le_antisymm (le_sup_right.trans_eq h) (embed_bot_le _)⟩,
    fun h => by rw [h.1, h.2, sup_idem]⟩

theorem imp_iff : run ρ (p.imp q) = BOT ↔ (run ρ p = BOT → run ρ q = BOT) := by
  simp only [imp, ne_eq, neg_iff, both_iff, not_and, not_not]

theorem run_ann : run ρ p.ann = annihilator (run ρ p) := by
  simp only [ann, run, run_shift, cons, cut_eval]

theorem le_iff : run ρ (p.le q) = BOT ↔ run ρ p ≤ run ρ q := by
  rw [le, run, run_ann, annihilator_apply_eq_bot]

theorem eq_iff : run ρ (p.eq q) = BOT ↔ run ρ p = run ρ q := by
  rw [eq, both_iff, le_iff, le_iff, le_antisymm_iff]

theorem num_iff : run ρ p.num = BOT ↔ ∃ n, run ρ p = numeral n := by
  rw [num, both_iff, eq_iff, eq_iff, ← number_iff]
  rfl

theorem all_iff : run ρ p.all = BOT ↔ ∀ x, x ≠ BOT → run (cons x ρ) p = BOT := by
  simp only [all, run, cut_zero, ne_eq, neg_iff, not_not]

theorem allNat_iff : run ρ p.allNat = BOT ↔ ∀ n, run (cons (numeral n) ρ) p = BOT := by
  rw [allNat, all_iff]
  simp only [imp_iff, num_iff, run, cons]
  constructor
  · exact fun h n => h _ (numeral_ne n) ⟨n,rfl⟩
  · rintro h _ _ ⟨n,rfl⟩
    exact h n

theorem run_collect : run ρ p.collect = name (fun n => run (cons (numeral n) ρ) p = BOT) := by
  have h (x : Completion) : run (cons x ρ)
      (allNat ((p.ren (up Nat.succ)).imp (ap (var 1) (var 0)))) = BOT ↔
      x ≤ name (fun n => run (cons (numeral n) ρ) p = BOT) := by
    have env (n : ℕ) : cons (numeral n) (cons x ρ) ∘ up Nat.succ = cons (numeral n) ρ := by
      funext i
      cases i <;> rfl
    rw [allNat_iff, name_le]
    simp only [imp_iff, run_ren, env, run, cons, reads]
  rw [collect, run]
  apply le_antisymm
  · exact cut_le.mpr fun x hx => (h x).mp hx
  · exact le_iSup_of_le ⟨_, (h _).mpr le_rfl⟩ le_rfl

theorem collect_beta (n : ℕ) :
    app (run ρ p.collect) (numeral n) = BOT ↔ run (cons (numeral n) ρ) p = BOT := by
  rw [run_collect]
  exact reads_name _ _

end Raw
end Hstar.Observation.Completion.Cut
