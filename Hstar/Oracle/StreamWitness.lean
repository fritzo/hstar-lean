module

public import Hstar.Oracle.ShallowLogic
import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.StreamNames
import Hstar.Oracle.StreamMaps

/-! # One equation with a shared witness

The image of any continuous map from Baire space has an existential
equation on arbitrary names. One pair of fixed programs checks totality
of the witness. The only parameter is a realizer of the map.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open PartrecCompiler (num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "G" => embed natGuard

variable {α : Type} (a : α → Completion)

/-- The quantified witness is an unrestricted completed behavior. -/
def Solvable (P : Set (ℕ → α)) :=
  ∃ f g, ∀ s x, Names a s x → (s ∈ P ↔ ∃ y, app f (pair x y) = app g (pair x y))

theorem guard_eq (x y : Completion) : app G x = app G y ↔
    ∀ n, app x (embed (num n)) = app y (embed (num n)) := by
  rw [le_antisymm_iff, natGuard_le, natGuard_le]
  exact ⟨fun h n => le_antisymm (h.1 n) (h.2 n),
    fun h => ⟨fun n => (h n).le, fun n => (h n).ge⟩⟩

theorem pair_eq (x y u v : Completion) : pair x y = pair u v ↔ x = u ∧ y = v := by
  rw [le_antisymm_iff, Shallow.pair_le_iff, Shallow.pair_le_iff,
    le_antisymm_iff (a := x), le_antisymm_iff (a := y)]
  exact and_and_and_comm

/-- Check the cast and the totality test on each output simultaneously. -/
def checkLeft := concrete.push (comp G (app B (embed DiscreteTestable.nat.cast)))
  (comp G (app B (embed DiscreteTestable.nat.test)))

def checkRight := concrete.push G (app K (app G (app K I)))

theorem check_iff (y : Completion) :
    app checkLeft y = app checkRight y ↔ ∃ t, Names (fun i => embed (num i)) t y := by
  rw [checkLeft, checkRight, push_at, push_at, pair_eq, comp_apply, comp_apply, k_apply,
    guard_eq, guard_eq]
  change ((∀ n, app (comp _ y) (embed (num n)) = _) ∧
    (∀ n, app (comp _ y) (embed (num n)) = _)) ↔ _
  simp only [comp_apply, k_apply]
  constructor
  · intro h
    have exists_letter (n) : ∃ m, app y (embed (num n)) = embed (num m) :=
      (Cut.number_iff _).mp ⟨h.1 n,h.2 n⟩
    choose t ht using exists_letter
    exact ⟨t,ht⟩
  rintro ⟨t,h⟩
  have ht (n) := (Cut.number_iff _).mpr ⟨t n, h n⟩
  exact ⟨fun n => (ht n).1, fun n => (ht n).2⟩

def graphLeft := concrete.push (comp G concrete.hd) (comp checkLeft concrete.tl)
def graphRight (p : Completion) :=
  concrete.push (comp G (comp p concrete.tl)) (comp checkRight concrete.tl)

theorem graph_iff (p x y : Completion) :
    app graphLeft (pair x y) = app (graphRight p) (pair x y) ↔
      (∀ n, app x (embed (num n)) = app (app p y) (embed (num n))) ∧
      ∃ t, Names (fun i => embed (num i)) t y := by
  simp only [graphLeft, graphRight, push_at, comp_apply, hd_pair, tl_pair, pair_eq,
    guard_eq, check_iff]

variable {a}

theorem solvable_range (ha : Separated a) [TopologicalSpace α] [DiscreteTopology α]
    {F : (ℕ → ℕ) → ℕ → α} (h : Continuous F) : Solvable a (Set.range F) := by
  obtain ⟨p,hp⟩ := lift_continuous num_separated a h
  refine ⟨graphLeft, graphRight p, fun s x hx => ?_⟩
  constructor
  · rintro ⟨t,rfl⟩
    let y := table (fun i => embed (num i)) t
    have hy : Names (fun i => embed (num i)) t y := names_table _ _
    exact ⟨y,(graph_iff _ _ _).mpr ⟨fun n => (hx n).trans (hp t y hy n).symm, t, hy⟩⟩
  rintro ⟨y,e⟩
  obtain ⟨eq,t,hy⟩ := (graph_iff p x y).mp e
  exact ⟨t, funext fun n => ha.injective
    (((hp t y hy n).symm.trans (eq n).symm).trans (hx n))⟩

theorem solvable_empty : Solvable a ∅ := by
  refine ⟨BOT, TOP, fun _ _ _ => iff_of_false id ?_⟩
  rintro ⟨y,h⟩
  rw [bot_apply, top_apply] at h
  exact Behavior.bot_ne_top (embedding.injective h)

end Hstar.Observation.Completion.StreamOrder
