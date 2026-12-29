module

public import Hstar.Oracle.InductiveReflection
public import Hstar.Oracle.StreamNames
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.GuardedGeneration
import Hstar.Oracle.HornFamilies

/-! # Accessibility in open families of countable graphs

Each edge is an open condition on the stream. A single completed program
implements the operation taking a set of vertices to the vertices with all
successors in that set. Its least fixed point is the accessible part.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Kernel Generation
open Shallow.Basis (concrete hd_pair tl_pair)
open PartrecCompiler (num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "S" => embed (Algebra.denote Term.s)

variable {α : Type} [TopologicalSpace α] [DiscreteTopology α]
variable {a : α → Completion}

theorem graph_operator (ha : Separated a) (E : ℕ → ℕ → Set (ℕ → α))
    (ho : ∀ i j, IsOpen (E i j)) :
    ∃ f, ∀ s x, Names a s x → ∀ (X : Set ℕ) i,
      (i ∈ operator (app f x) X ↔ ∀ j, s ∈ E i j → j ∈ X) := by
  choose t ht using fun i j => select_open ha (ho i j)
  let row := fun i j => app (app S (comp (t i j) concrete.hd))
    (comp (app box (embed (num j))) concrete.tl)
  refine ⟨app Horn.curryConsumer (pack fun i => ⨆ j, row i j), fun s x hx X i => ?_⟩
  change app (app (app _ x) (reprSet X)) (embed (num i)) = BOT ↔ _
  rw [Horn.curry_at, pack_at, iSup_app_left]
  have cell (j) : app (row i j) (pair x (reprSet X)) = BOT ↔ (s ∈ E i j → j ∈ X) := by
    have h := ht i j s x hx
    simp only [row, subs_apply, comp_apply, hd_pair, tl_pair, box_at]
    by_cases e : s ∈ E i j
    · rw [h.1 e, identity_apply, imp_iff_right e]
      exact Set.ext_iff.mp (extent_repr X) j
    rw [h.2 e, bot_apply]
    exact iff_of_true rfl (fun u => (e u).elim)
  exact ⟨fun h j => (cell j).mp (le_antisymm ((le_iSup _ j).trans_eq h) (embed_bot_le _)),
    fun h => le_antisymm (iSup_le fun j => ((cell j).mpr (h j)).le) (embed_bot_le _)⟩

/-- A point outside the least fixed point can always be extended. -/
theorem total_iff_no_path {F : Set ℕ →o Set ℕ} {E : ℕ → ℕ → Prop}
    (h : ∀ X i, i ∈ F X ↔ ∀ j, E i j → j ∈ X) :
    F.lfp = Set.univ ↔ ¬ ∃ p : ℕ → ℕ, ∀ n, E (p n) (p (n+1)) := by
  constructor
  · rintro eq ⟨p,hp⟩
    have pre : F (Set.range p)ᶜ ⊆ (Set.range p)ᶜ := by
      rintro _ hi ⟨n,rfl⟩
      exact (h _ _).mp hi _ (hp n) ⟨n+1,rfl⟩
    have sub := F.lfp_le pre
    rw [eq] at sub
    exact sub (Set.mem_univ _) ⟨0,rfl⟩
  intro none
  apply Set.eq_univ_of_forall
  intro i
  by_contra hi
  let D := {j // j ∉ F.lfp}
  have next (u : D) : ∃ v : D, E u.val v.val := by
    by_contra bad
    apply u.property
    apply F.map_lfp.le
    rw [h]
    exact fun j e => by_contra fun hj => bad ⟨⟨j,hj⟩, e⟩
  choose step hs using next
  let p : ℕ → D := Nat.rec ⟨i,hi⟩ fun _ u => step u
  exact none ⟨fun n => (p n).val, fun n => hs (p n)⟩

end Hstar.Observation.Completion.StreamOrder
