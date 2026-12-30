module

public import Hstar.Oracle.HenkinSchedule
public import Hstar.Oracle.HenkinStep
public import Hstar.Oracle.HenkinPositions
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Data.Finset.Attr
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Fair extension decides each formula at every tuple of names
-/

@[expose] public noncomputable section
namespace Hstar.Membership.Henkin
open Filter
variable {n : Nat} {t : Nat}

def request (t : Nat) (r : Request) := inst t r.2.1 r.2.2

structure Chain where
  ctx : ∀ t : Nat, List (Formula (t + 1))
  good : ∀ t, Good (ctx t)
  extends_ctx : ∀ t, (ctx t).map Formula.shift ⊆ ctx (t + 1)
  fulfils : ∀ t, progress (request t (task t)) (ctx (t + 1))

theorem start {l : List Sentence} (h : Good l) : ∃ c : Chain, c.ctx 0 = l.map Formula.shift := by
  let f : ∀ t : Nat, {g : List (Formula (t + 1)) // Good g} :=
    Nat.rec ⟨_,h.shift⟩ (fun t g =>
      ⟨(advance g.2 (request t (task t))).choose,(advance g.2 (request t (task t))).choose_spec.1⟩)
  exact ⟨⟨fun t => (f t).1,fun t => (f t).2,
    fun t => (advance (f t).2 (request t (task t))).choose_spec.2.1,
    fun t => (advance (f t).2 (request t (task t))).choose_spec.2.2⟩,rfl⟩

namespace Chain
variable (c : Chain)

def Has (p : Formula n) (σ : Fin n → Nat) :=
  ∀ᶠ t in atTop, Nonempty (Proof (c.ctx t) (inst t p σ))

theorem keep {p : Formula n} {σ : Fin n → Nat} (h : Ready σ t) (i : inst t p σ ∈ c.ctx t) :
    c.Has p σ := by
  apply eventually_atTop.mpr
  refine ⟨t,fun k j => use_mem ?_⟩
  induction k, j using Nat.le_induction with
  | base => exact i
  | succ k u ih =>
    rw [← step p (show Ready σ k from fun a => Nat.le_trans (h a) u)]
    exact c.extends_ctx k (List.mem_map_of_mem ih)

theorem offered (p : Formula n) (σ : Fin n → Nat) :
    ∃ t, Ready σ t ∧ progress (inst t p σ) (c.ctx (t + 1)) := by
  obtain ⟨k,e⟩ := bound σ
  obtain ⟨i,h,w⟩ := scheduled ⟨n,p,σ⟩ k
  have g := c.fulfils i
  rw [w] at g
  exact ⟨i,fun a => Nat.le_trans (e a) h,g⟩

theorem shifted {p : Formula n} {σ : Fin n → Nat} (h : Ready σ t)
    (i : (inst t p σ).shift ∈ c.ctx (t + 1)) : c.Has p σ := by
  rw [step p h] at i
  exact c.keep (fun a => Nat.le_succ_of_le (h a)) i

theorem fresh_has {p : Formula (n + 1)} {σ : Fin n → Nat} (h : Ready σ t)
    (i : p.rename (lift (pos t ∘ σ)) ∈ c.ctx (t + 1)) : c.Has p (Fin.cases (t + 1) σ) := by
  rw [fresh p h] at i
  apply c.keep _ i
  intro a
  cases a using Fin.cases with
  | zero => exact Nat.le_refl _
  | succ j => exact Nat.le_succ_of_le (h j)

theorem neg (p : Formula n) (σ : Fin n → Nat) : c.Has p.neg σ ↔ ¬ c.Has p σ := by
  refine ⟨fun a b => ?_,fun b => ?_⟩
  · obtain ⟨i,⟨d⟩,⟨e⟩⟩ := (b.and a).exists
    exact c.good i _ d e
  obtain ⟨i,h,u,_⟩ := c.offered p σ
  exact c.shifted h (u.resolve_left fun j => b (c.shifted h j))

theorem has_all (p : Formula (n + 1)) (σ : Fin n → Nat) :
    c.Has p.all σ ↔ ∀ i, c.Has p (Fin.cases i σ) := by
  constructor
  · intro u i
    refine u.mono fun t d => ?_
    rw [← plug]
    exact ⟨.allE (pos t i) (Classical.choice d)⟩
  intro h
  obtain ⟨t,k,_,_,a⟩ := c.offered p.all σ
  apply c.shifted k
  refine (a _ rfl).resolve_right fun i => ?_
  exact (c.neg _ _).mp (c.fresh_has (p := p.neg) k i) (h _)

theorem has_ex (p : Formula (n + 1)) (σ : Fin n → Nat) :
    c.Has p.ex σ ↔ ∃ i, c.Has p (Fin.cases i σ) := by
  constructor
  · intro h
    obtain ⟨t,k,_,a,_⟩ := c.offered p.ex σ
    refine ⟨t + 1,c.fresh_has k ?_⟩
    exact (a _ rfl).resolve_left fun i => (c.neg _ _).mp (c.shifted (p := p.ex.neg) k i) h
  rintro ⟨i,u⟩
  refine u.mono fun t d => ?_
  rw [← plug] at d
  exact ⟨.exI (pos t i) (Classical.choice d)⟩
end Chain

end Hstar.Membership.Henkin
