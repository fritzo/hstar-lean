module

public import Hstar.Oracle.TupleTables
import Hstar.Oracle.CompletedOrder

/-! # One complement principle for every arity

Any generated carrier with a decoder can store finite tuples. Only the
round trip on valid inputs matters. The inverse can act arbitrarily on
unused codes. The arithmetic pairing programs enter this reduction alone.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete push_at hd_pair tl_pair bin_at)
open PartrecCompiler (num pairC leftC rightC pair_num left_num right_num)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

variable {M : Completion → Prop} {z s k a b : Completion}

def convertData (k a b : Completion) :=
  app (concrete.foldWith (Splits.fold k) (app K a) (comp K b)) BOT

theorem convertData_at (h : Splits z s k) (a b : Completion) (n : ℕ) :
    app (convertData k a b) (run z s n) = run a b n := by
  induction n with
  | zero => rw [convertData, run, h.isFold.seed, k_apply, run]
  | succ n ih =>
    unfold convertData at *
    rw [run, h.isFold.next, ih, comp_apply, k_apply, run]

theorem ClosedPrograms.convert (m : ClosedPrograms M) (hk : M k) (ha : M a) (hb : M b) :
    M (convertData k a b) :=
  m.ap (m.ap (m.ap (m.fold hk) (m.ap (m.finite _) ha))
    (m.compose (m.finite _) hb)) (m.finite _)

theorem run_num (n : ℕ) : run K R n = embed (num n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, app_embed]; rfl

/-- The encoder lands in the smaller domain. The decoder undoes it there. -/
def Retracts (M D E : Completion → Prop) :=
  ∃ f g, M f ∧ M g ∧ ∀ x, D x → E (app f x) ∧ app g (app f x) = x

variable {D E F : Completion → Prop}

theorem Retracts.trans (m : ClosedPrograms M) (d : Retracts M D E) (e : Retracts M E F) :
    Retracts M D F := by
  obtain ⟨a,b,ma,mb,h⟩ := d
  obtain ⟨c,d,mc,md,g⟩ := e
  refine ⟨comp c a,comp b d,m.compose mc ma,m.compose mb md, fun x hx => ?_⟩
  obtain ⟨v,w⟩ := h x hx
  obtain ⟨i,j⟩ := g _ v
  rw [comp_apply,comp_apply,j,w]
  exact ⟨i,rfl⟩

theorem scott_retract (h : Splits z s k) (m : ClosedPrograms M) (hz : M z) (hs : M s)
    (hk : M k) : Retracts M (Data K R) (Data z s) := by
  refine ⟨convertData I z s,convertData k K R,m.convert (m.finite _) hz hs,
    m.convert hk (m.finite _) (m.finite _),?_⟩
  rintro _ ⟨n,rfl⟩
  rw [convertData_at Splits.identity, convertData_at h]
  exact ⟨⟨n,rfl⟩,rfl⟩

theorem tuples_scott (h : Splits z s k) (m : ClosedPrograms M) (hz : M z) (hs : M s)
    (hk : M k) (n : ℕ) : Retracts M (Tuples z s n) (Data K R) := by
  induction n with
  | zero =>
    refine ⟨app K K,BOT,m.ap (m.finite _) (m.finite _),m.finite _, fun x hx => ?_⟩
    rw [k_apply, bot_apply]
    exact ⟨⟨0,rfl⟩,Eq.symm hx⟩
  | succ n ih =>
    obtain ⟨a,b,ma,mb,g⟩ := ih
    let l := comp (convertData k K R) concrete.hd
    have ml : M l := m.compose (m.convert hk (m.finite _) (m.finite _)) m.hd
    refine ⟨concrete.bin (embed pairC) l (comp a concrete.tl),
      concrete.push (comp (convertData I z s) (embed leftC)) (comp b (embed rightC)),
      m.ap (m.ap (m.finite _) (m.compose (m.finite _) ml)) (m.compose ma m.tl),
      m.push (m.compose (m.convert (m.finite _) hz hs) (m.finite _)) (m.compose mb (m.finite _)),?_⟩
    rintro _ ⟨_,t,⟨i,rfl⟩,ht,rfl⟩
    obtain ⟨⟨j,ej⟩,eb⟩ := g t ht
    unfold l
    rw [bin_at, comp_apply, hd_pair, convertData_at h, comp_apply, tl_pair, ← ej,
      run_num i, run_num j, app_embed, app_embed, pair_num]
    refine ⟨⟨i.pair j,run_num _⟩,?_⟩
    rw [push_at, comp_apply, comp_apply, app_embed, app_embed, left_num, right_num,
      Nat.unpair_pair, ← run_num, ← run_num, convertData_at Splits.identity, ej, eb]

def RelativeComplements (M D : Completion → Prop) :=
  ∀ p, M p → ∃ q, M q ∧ ∀ x, D x → (app q x = BOT ↔ app p x ≠ BOT)

theorem Retracts.complements (m : ClosedPrograms M) (d : Retracts M D E)
    (h : RelativeComplements M E) : RelativeComplements M D := by
  obtain ⟨a,b,ma,mb,f⟩ := d
  intro p mp
  obtain ⟨q,mq,g⟩ := h _ (m.compose mp mb)
  refine ⟨comp q a,m.compose mq ma,fun x hx => ?_⟩
  obtain ⟨v,w⟩ := f _ hx
  rw [comp_apply, g _ v, comp_apply, w]

theorem unary_tables (h : Splits z s k) (m : ClosedPrograms M) (hz : M z) (hs : M s)
    (hk : M k) (hc : RelativeComplements M (Data z s)) : TableComplements M z s := by
  intro n
  exact Retracts.complements m
    (Retracts.trans m (tuples_scott h m hz hs hk n) (scott_retract h m hz hs hk)) hc

end Hstar.Observation.Completion.Reflection
