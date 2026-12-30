module

public import Hstar.Oracle.OrbitSplit
public import Hstar.Oracle.RecursiveGuard
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Rank-zero recognition and folds on a locally decoded orbit
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.OrbitSplit
open Generation Basis Reflection.Finite Splits
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)
variable {z s k : Completion}

theorem inspect_seed (h : OrbitSplit z s k) (p q : Completion) :
    app (inspect k p q) z = p := by
  rw [inspect, comp_apply, h.seed, Trees.casesOf, comp_apply, box_at, box_at, k_apply]

theorem inspect_next (h : OrbitSplit z s k) (p q : Completion) (n : ℕ) :
    app (inspect k p q) (app s (run z s n)) = app q (run z s n) := by
  rw [inspect, comp_apply, h.atNext, Trees.casesOf, comp_apply, box_at, box_at]
  approximate_completion
  exact Behavior.inr_apply _ _ _


theorem probe_run (h : OrbitSplit z s k) (n m : ℕ) :
    app (probe k n) (run z s m) = if n = m then I else BOT := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rw [probe, run, h.inspect_seed, ite_eq_left rfl]
    | succ m => rw [probe, run, h.inspect_next, bot_apply, ite_eq_right (Nat.zero_ne_add_one m)]
  | succ n ih =>
    cases m with
    | zero => rw [probe, run, h.inspect_seed, ite_eq_right (Nat.succ_ne_zero n)]
    | succ m => simp only [probe, run, h.inspect_next, ih, Nat.succ.injEq]


theorem injective (h : OrbitSplit z s k) : Function.Injective (run z s) := by
  intro n m eq
  by_contra ne
  have t := h.probe_run n n
  rw [ite_eq_left rfl, eq, h.probe_run, ite_eq_right ne] at t
  exact Plotkin.idB_ne_bot (embedding.injective t.symm)

theorem represent (h : OrbitSplit z s k) (P : ℕ → Prop) :
    ∃ p, (fun n => app p (run z s n) = BOT) = P := by
  obtain ⟨p, hp⟩ := hasKernels_iff.mpr h.selectable.isolated (fun x => ∃ m, run z s m = x ∧ P m)
  refine ⟨p, funext fun n => propext ?_⟩
  rw [hp _ ⟨n, rfl⟩]
  exact ⟨by rintro ⟨m, he, hm⟩; exact h.injective he ▸ hm, fun hn => ⟨n, rfl, hn⟩⟩


theorem fixedProbe (h : OrbitSplit z s k) (n : ℕ) :
    app (fixedTest k) (run z s n) = probe k n := by
  induction n with
  | zero => rw [run,fixed_at,h.inspect_seed]
  | succ n ih =>
    rw [run,fixed_at,h.inspect_next,comp_apply,ih]
    apply ext_app
    intro x
    rw [Reflection.Small.previous_at]
    rfl

theorem recognizes (h : OrbitSplit z s k) (x : Completion) :
    select (orbit z s) (app (fixedTest k) x) = app box x ↔ ∃ n, run z s n = x := by
  refine ⟨fun e => (select_box_iff (orbit_enumerates z s) h.selectable x).mp ⟨_,e⟩,?_⟩
  rintro ⟨n,rfl⟩
  rw [h.fixedProbe,h.probeBox]

theorem foldSeed (h : OrbitSplit z s k) (f a x : Completion) :
    app (app (concrete.foldWith (fold k) f a) x) z = app f x := by
  rw [fold_at,h.seed,k_apply]

theorem foldNext (h : OrbitSplit z s k) (f a x : Completion) (n : ℕ) :
    let u := app (concrete.foldWith (fold k) f a) x
    app u (app s (run z s n)) = app (app a (app u (run z s n))) x := by
  have right (y p q : Completion) : app (app (app R y) p) q = app q y := by
    approximate_completion
    exact Behavior.inr_apply _ _ _
  dsimp only
  rw [fold_at,h.atNext,right,comp_apply,tran_apply]

end Hstar.Observation.Completion.Shallow.OrbitSplit
