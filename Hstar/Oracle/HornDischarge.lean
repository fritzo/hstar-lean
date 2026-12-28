module

public import Hstar.Oracle.HornArithmetic
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Horn implications and facts in the same principal ideal -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Horn

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "S" => embed (Algebra.denote Term.s)
local notation "C" => embed (Algebra.denote Term.c)
local notation "K" => embed (Algebra.denote Term.k)

/-- An implication operates on a candidate table, testing one address. -/
def gate (x f : Completion) := app (app S (app (app C I) x)) f

theorem gate_apply (x f t : Completion) :
    app (gate x f) t = app (app t x) (app f t) := by
  rw [gate, subs_apply, tran_apply, identity_apply]

/-- The constant map embedding is left adjoint to evaluation at bottom. -/
theorem const_le_iff (a b : Completion) : app K a ≤ b ↔ a ≤ app b BOT := by
  constructor
  · intro h
    simpa only [k_apply] using app_mono h (le_refl BOT)
  intro h
  apply le_of_app_le
  intro t
  rw [k_apply]
  exact h.trans (app_mono le_rfl (embed_bot_le _))

theorem below_iff (f g : Completion) :
    f ≤ app V g ↔ ∀ t, app g t ≤ t → app f t ≤ t := by
  constructor
  · intro h t ht
    exact (app_mono h le_rfl).trans (closure_fixed ht).le
  intro h
  apply le_of_app_le
  exact fun t => (app_mono le_rfl (le_closure g t)).trans (h _ (map_closure_le g t))

/-- Only the address and continuation vary for a fixed closure. -/
theorem discharge {g x f : Completion} (hx : I ≤ app (app (app V g) BOT) x)
    (hf : gate x f ≤ app V g) : f ≤ app V g := by
  apply (below_iff _ _).mpr
  intro t ht
  have h := (below_iff _ _).mp hf t ht
  rw [gate_apply] at h
  have hi := hx.trans (app_mono (closure_le (embed_bot_le t) ht) le_rfl)
  exact (identity_apply _).ge.trans ((app_mono hi le_rfl).trans h)

/-- Seed the closure at every input. -/
def theory (g b : Completion) := app V (g ⊔ app K b)

theorem theory_bot (g b : Completion) : app (theory g b) BOT = app (app V g) b := by
  have h := map_closure_le (g ⊔ app K b) BOT
  rw [sup_app, k_apply, sup_le_iff] at h
  refine le_antisymm (closure_le (embed_bot_le _) ?_) (closure_le h.2 h.1)
  rw [sup_app, k_apply]
  exact sup_le (map_closure_le _ _) (le_closure _ _)

theorem seeded_iff (g b f : Completion) :
    f ≤ theory g b ↔ ∀ t, b ≤ t → app g t ≤ t → app f t ≤ t := by
  rw [theory, below_iff]
  simp only [sup_app, k_apply, sup_le_iff]
  exact ⟨fun h t hb hg => h t ⟨hg,hb⟩, fun h t ht => h t ht.2 ht.1⟩

def address (n : ℕ) := embed (PartrecCompiler.num n)

theorem clause_eq (e : Edge) : embed (step e) =
    gate (address e.left) (gate (address e.right) (app K (row e.out))) := by
  apply ext_app
  intro t
  rw [step_apply, gate_apply, gate_apply, k_apply]
  rfl

def rules (r : Edge → Prop) (seed : ℕ) := theory (generator r) (row seed)

variable {r : Edge → Prop} {seed n : ℕ}

theorem fact_iff : app K (row n) ≤ rules r seed ↔ Nonempty (Proof r seed n) := by
  rw [const_le_iff, rules, theory_bot]
  exact hull_iff

theorem observe (h : app K (row n) ≤ rules r seed) :
    I ≤ app (app (rules r seed) BOT) (address n) := by
  have hh := app_mono ((const_le_iff _ _).mp h) (le_refl (address n))
  have he : app (row n) (address n) = I := (row_read n n).trans (ite_eq_left rfl)
  exact he.ge.trans hh

theorem clause_le {e : Edge} (he : r e) : embed (step e) ≤ rules r seed := by
  refine (seeded_iff _ _ _).mpr fun t _ ht => ?_
  exact (app_mono (show embed (step e) ≤ generator r from
    le_iSup_of_le ⟨e,he⟩ le_rfl) le_rfl).trans ht

theorem Proof.discharge_le (d : Proof r seed n) : app K (row n) ≤ rules r seed := by
  induction d with
  | start =>
    apply (seeded_iff _ _ _).mpr
    intro t hb _
    rwa [k_apply]
  | fire e he _ _ i j =>
    have h := clause_le (seed := seed) he
    rw [clause_eq] at h
    exact discharge (observe j) (discharge (observe i) h)

end Hstar.Observation.Completion.Horn

namespace Hstar.Power
open Observation Completion Cut Horn

def query (p : Pred []) :=
  app (embed (Algebra.denote Term.k)) (Horn.row (idx (.seq [] .unit (lower p))))

theorem query_le {p : Pred []} (d : Deriv .full p) :
    query p ≤ rules edges (idx .unit) :=
  (hornProof d).discharge_le

theorem query_sound (p : Pred []) (h : query p ≤ rules edges (idx .unit)) :
    Holds (Γ := []) (fun v => nomatch v) p :=
  hornProof_sound p (hull_iff.mpr (fact_iff.mp h))

end Hstar.Power
