module

public import Hstar.Oracle.InductiveReflection
public import Hstar.Oracle.FiniteProjection
import Hstar.Oracle.CompletedOrder

/-! # A finite family with no uniform least fixed point program

From each position in a bit stream draw edges to all later true bits.
All positions are inductively accessible exactly for streams with finitely
many true bits. This prevents even a uniform order test of totality.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.StreamOrder
open Kernel Generation
open PartrecCompiler (num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "V" => embed (Algebra.denote Term.closure)

/-- Given x and p, join p at all strictly later true positions of x. -/
def later := comp (app B (comp (Orbit.shift R) (app V (Orbit.shift R))))
  (comp S (app B positive))

theorem later_finite : ∃ t : Term, embed (Algebra.denote t) = later := by
  simp only [later, positive, Orbit.shift, comp, box, app_embed]
  exact ⟨ClosedLambda.termOf _, congrArg embed (ClosedLambda.denote_termOf _)⟩

theorem later_at {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) (X : Set ℕ) (n : ℕ) :
    n ∈ operator (app later x) X ↔ ∀ m, n < m → s m = true → m ∈ X := by
  let p := reprSet X
  let q := app (app S (comp positive x)) p
  have eq : app (app later x) p = app (Orbit.shift R) (Orbit.search R q) := by
    rw [later, comp_apply, comp_apply]
    change app (comp (comp (Orbit.shift R) (app V (Orbit.shift R))) (app S (comp positive x))) p = _
    rw [comp_apply, comp_apply]
    rfl
  have step (i : ℕ) : app R (embed (num (n+1+i))) = embed (num (n+1+(i+1))) := by
    rw [app_embed]
    rfl
  have cell (i : ℕ) : app q (embed (num i)) = BOT ↔ (s i = true → i ∈ X) := by
    have e : app p (embed (num i)) = BOT ↔ i ∈ X := Set.ext_iff.mp (extent_repr X) i
    rw [show q = app (app S (comp positive x)) p from rfl, subs_apply, comp_apply,
      hx i, positive, comp_apply, box_at, box_at, bit_at]
    cases s i <;> simp [identity_apply, bot_apply, e]
  change app (app (app later x) p) (embed (num n)) = BOT ↔ _
  rw [eq, Orbit.shift_at, show app R (embed (num n)) = embed (num (n+1)) by rw [app_embed]; rfl,
    Orbit.search_at R q _ step]
  constructor
  · intro h m hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
    apply (cell _).mp
    exact le_antisymm ((le_iSup _ i).trans_eq h) (embed_bot_le _)
  intro h
  exact le_antisymm (iSup_le fun i => ((cell _).mpr (h _ (by omega))).le) (embed_bot_le _)

theorem later_total {s : ℕ → Bool} {x : Completion} (hx : Names bit s x) :
    s ∈ recurringᶜ ↔ (operator (app later x)).lfp = Set.univ := by
  let F := operator (app later x)
  constructor
  · intro h
    obtain ⟨n,hn⟩ := not_forall.mp (show ¬ ∀ n, ∃ m, n ≤ m ∧ s m = true from h)
    have go (k m : ℕ) (le : n ≤ m + k) : m ∈ F.lfp := by
      induction k generalizing m with
      | zero =>
        rw [← F.map_lfp]
        exact (later_at hx _ _).mpr fun i hi ht => (hn ⟨i,by omega,ht⟩).elim
      | succ k ih =>
        rw [← F.map_lfp]
        exact (later_at hx _ _).mpr fun i hi _ => ih i (by omega)
    exact Set.eq_univ_of_forall fun m => go n m (by omega)
  intro h recurs
  have empty : F ∅ ⊆ ∅ := by
    intro n nh
    obtain ⟨m,hm,ht⟩ := recurs (n+1)
    exact (later_at hx _ _).mp nh m hm ht
  suffices h0 : 0 ∈ F.lfp from F.lfp_le empty h0
  change 0 ∈ (operator (app later x)).lfp
  rw [h]
  trivial

/-- Checking that induction covers all positions requires more than order. -/
theorem no_total_order :
    ¬ ∃ a b, ∀ f, (operator f).lfp = Set.univ ↔ app a f ≤ app b f := by
  rintro ⟨a,b,h⟩
  apply finite_not_expresses
  refine ⟨comp a later, comp b later, fun s x hx => ?_⟩
  rw [comp_apply, comp_apply, later_total hx, h]

/-- Even an arbitrary completed program cannot return a name uniformly.
No canonical form is required of its output. -/
theorem no_least_program :
    ¬ ∃ u, ∀ f, extent (app u f) = (operator f).lfp := by
  rintro ⟨u,h⟩
  refine no_total_order ⟨comp project u, app K (reprSet Set.univ), fun f => ?_⟩
  rw [comp_apply, k_apply, ← repr_extent, h, repr_order]
  exact ⟨fun e => e ▸ Set.Subset.rfl, fun sub => Set.Subset.antisymm (Set.subset_univ _) sub⟩

end Hstar.Observation.Completion.StreamOrder
