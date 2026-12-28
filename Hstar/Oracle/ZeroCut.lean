module

public import Hstar.Oracle.DomainGuard
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.Induction
import Hstar.Oracle.Total

/-! # A numerical predicate as the zero set of an arbitrary value -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut
open PartrecCompiler (num eqC eq_num)
open ClosedLambda (lam1 cst)
open scoped ClosedLambda

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

/-- The zero fiber of a family. The family need not be monotone. -/
def cut (f : Completion → Completion) : Completion :=
  ⨆ x : {x // f x = BOT}, x.val

theorem cut_le {f : Completion → Completion} {z : Completion} :
    cut f ≤ z ↔ ∀ x, f x = BOT → x ≤ z :=
  ⟨fun h x hx => (le_iSup (fun x : {x // f x = BOT} => x.val) ⟨x,hx⟩).trans h,
    fun h => iSup_le fun x => h x.val x.property⟩

theorem cut_zero (f : Completion → Completion) :
    cut f = BOT ↔ ∀ x, x ≠ BOT → f x ≠ BOT := by
  constructor
  · intro h x hx hx'
    exact hx (le_antisymm (cut_le.mp h.le x hx') (embed_bot_le _))
  · intro h
    exact le_antisymm (cut_le.mpr fun x hx => (by_contra fun hn => h x hn hx : x = BOT).le)
      (embed_bot_le _)

theorem cut_const (x : Completion) : cut (fun _ => x) = BOT ↔ x ≠ BOT :=
  (cut_zero _).trans ⟨fun h => h TOP (fun e => Behavior.bot_ne_top
    (embedding.injective e.symm)), fun h _ _ => h⟩

theorem cut_eval (x : Completion) : cut (fun h => app h x) = annihilator x := rfl

theorem order_iff (x y : Completion) :
    app (cut (fun h => app h y)) x = BOT ↔ x ≤ y := annihilator_apply_eq_bot

abbrev numeral (n : ℕ) := embed (num n)
def reads (x : Completion) (n : ℕ) := app x (numeral n) = BOT

theorem num_inj {m n : ℕ} (h : numeral m = numeral n) : m = n := by
  apply DiscreteTestable.nat.encode_injective
  change TestingLogic.Testable.numeral m = TestingLogic.Testable.numeral n
  rw [Reach.numeral_eq, Reach.numeral_eq]
  exact embedding.injective h

def number (x : Completion) :=
  app (embed DiscreteTestable.nat.cast) x = x ∧ app (embed DiscreteTestable.nat.test) x = I

theorem number_iff (x : Completion) : number x ↔ ∃ n, x = numeral n := by
  have hd (a b : ℕ) (h : DiscreteTestable.nat.encode a ≤ DiscreteTestable.nat.encode b) :
      a = b := by
    by_contra hn
    have he := Behavior.app_mono
      (le_refl (Behavior.app DiscreteTestable.nat.eq (DiscreteTestable.nat.encode a))) h
    rw [DiscreteTestable.eq_encode, DiscreteTestable.eq_encode, ite_eq_left rfl, ite_eq_right hn] at he
    exact Plotkin.idB_ne_bot (le_bot_iff.mp he)
  refine (DiscreteTestable.nat.toTestable.completed_total_iff hd x).trans ?_
  apply exists_congr
  intro n
  change x = embed (TestingLogic.Testable.numeral n) ↔ _
  rw [Reach.numeral_eq]

theorem numeral_ne (n : ℕ) : numeral n ≠ BOT := by
  intro h
  have he : app (app (numeral n) TOP) TOP = TOP := by
    rw [numeral, app_embed, app_embed]
    cases n with
    | zero => exact congrArg embed (Behavior.k_apply _ _)
    | succ n => rw [PartrecCompiler.num_succ_apply, Behavior.top_apply]
  rw [h, bot_apply, bot_apply] at he
  exact Behavior.bot_ne_top (embedding.injective he)

/-- A nonzero table with no positive rows, including at zero. -/
def padding : Behavior := lam1 (v0 ⋆ cst ⊥ ⋆ cst ⊥)

theorem padding_reads (n : ℕ) : reads (embed padding) n := by
  unfold reads numeral
  rw [app_embed]
  apply congrArg embed
  unfold padding
  beta
  change Behavior.app (Behavior.app (num n) ⊥) ⊥ = ⊥
  cases n with
  | zero => exact Behavior.k_apply _ _
  | succ n => rw [PartrecCompiler.num_succ_apply, Behavior.bot_apply]

theorem padding_ne : embed padding ≠ BOT := by
  intro h
  have he := congrArg (fun x => app x TOP) h
  change app (embed padding) TOP = app BOT TOP at he
  rw [bot_apply, app_embed] at he
  apply Behavior.bot_ne_top
  symm
  have e := embedding.injective he
  unfold padding at e
  revert e
  beta
  intro htop
  change Behavior.app (Behavior.app Top.top ⊥) ⊥ = ⊥ at htop
  rw [Behavior.top_apply, Behavior.top_apply] at htop
  exact htop

/-- All constraints are upper bounds on observations, so the supremum is a solution. -/
def name (p : ℕ → Prop) := cut (fun x => ⨆ n : {n // p n}, app x (numeral n.val))

theorem name_le (p : ℕ → Prop) (x : Completion) :
    x ≤ name p ↔ ∀ n, p n → reads x n := by
  have zero (z : Completion) :
      (⨆ n : {n // p n}, app z (numeral n.val)) = BOT ↔ ∀ n, p n → reads z n := by
    constructor
    · intro h n hn
      exact le_antisymm ((le_iSup (fun i : {i // p i} => app z (numeral i.val))
        ⟨n,hn⟩).trans_eq h) (embed_bot_le _)
    · exact fun h => le_antisymm (iSup_le fun i => (h _ i.property).le) (embed_bot_le _)
  constructor
  · intro h n hn
    refine le_antisymm ((app_mono h le_rfl).trans ?_) (embed_bot_le _)
    rw [name, cut, iSup_app_left]
    exact iSup_le fun z => ((zero _).mp z.property n hn).le
  · intro h
    exact le_iSup_of_le ⟨x,(zero x).mpr h⟩ le_rfl

theorem name_ne (p : ℕ → Prop) : name p ≠ BOT := fun h =>
  padding_ne (le_antisymm (((name_le p _).mpr (fun n _ => padding_reads n)).trans_eq h)
    (embed_bot_le _))

theorem reads_name (p : ℕ → Prop) (n : ℕ) : reads (name p) n ↔ p n := by
  refine ⟨?_, (name_le p _).mp le_rfl n⟩
  intro h
  by_contra hn
  let row := embed (Behavior.app eqC (num n))
  have hr : row ≤ name p := by
    apply (name_le p _).mpr
    intro m hm
    unfold reads row numeral
    rw [app_embed, eq_num, ite_eq_right (show n ≠ m from fun e => hn (e.symm ▸ hm))]
  have hh := (app_mono hr (le_refl (numeral n))).trans_eq h
  unfold row numeral at hh
  rw [app_embed, eq_num, ite_eq_left rfl, embed_le_iff] at hh
  exact Plotkin.idB_ne_bot (le_bot_iff.mp hh)

end Hstar.Observation.Completion.Cut
