module

public import Hstar.KernelQuote.Context
public import Hstar.KernelQuote.Selectors
import Hstar.Pair.JoinObstruction

/-! # Finite selections of kernel observations -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-! ## A finite translation whose semantic and provable equalities coincide -/

namespace Table

variable {n : Nat} (p q : Fin n → Bool)

def read (t : Term) (i : Fin n) : Term :=
  dispatch t (fun j => if j = i then .identity else BOT)

theorem bit (i : Fin n) : val (read (code p) i) ≠ ⊥ ↔ p i = true := by
  rw [read,ne_eq,← le_bot_iff,dispatch_le]
  constructor
  · intro h
    by_contra e
    apply h
    intro j k
    rw [ite_eq_right (show j ≠ i from fun d => e (d ▸ k)),denote_bottom]
  intro h u
  have r := u i h
  rw [ite_eq_left rfl] at r
  exact identity_ne_bot (le_bot_iff.mp r)

theorem order : val (code p) ≤ val (code q) ↔ ∀ i, p i = true → q i = true := by
  constructor
  · intro h i e
    apply (bit q i).mp
    intro k
    apply (bit p i).mpr e
    unfold read dispatch at k ⊢
    rw [spine_value] at k ⊢
    exact le_bot_iff.mp ((applyList_mono h _).trans k.le)
  intro h
  have u (r : Fin n → Bool) (z : Behavior) :
      val (code r) ≤ z ↔ ∀ i, r i = true → val (projection i) ≤ z := by
    simpa only [code,applyList,List.mem_finRange,true_implies] using
      choices_le r projection (List.finRange n) [] z
  rw [u]
  exact fun i k => (u q _).mp le_rfl i (h i k)

theorem meaning : val (code p) = val (code q) ↔ p = q := by
  rw [le_antisymm_iff,order,order]
  refine ⟨fun h => funext fun i => ?_,fun h => by subst q; simp⟩
  have k := h.1 i
  have l := h.2 i
  cases hp : p i <;> cases hq : q i <;> simp_all

variable {s : Bundle}

theorem proved (j : Certified s) : Proves s (.eq (code p) (code q)) ↔ p = q := by
  constructor
  · intro e
    exact (meaning p q).mp (Observation.Completion.embedding.injective (e.sound j))
  rintro rfl
  exact .refl _

theorem check (i : Head.rules ⊆ s) (j : Certified s) (k : Fin n) :
    Proves s (.nle (read (code p) k) BOT) ↔ p k = true :=
  (Head.exact i j _).trans (bit p k)

end Table

/-! ## Application alone transports a literal answer set to a new selection -/

namespace Table

variable {n m : Nat}

/-- A target slot reads a chosen source slot. Slots may repeat or be dropped. -/
def reindex (r : Fin m → Fin n) (x : Term) : Term :=
  dispatch x (fun i => code fun j => decide (r j = i))

theorem code_bound (p : Fin n → Bool) (z : Behavior) :
    val (code p) ≤ z ↔ ∀ i, p i = true → val (projection i) ≤ z := by
  simpa only [code,applyList,List.mem_finRange,true_implies] using
    choices_le p projection (List.finRange n) [] z

theorem permute (p : Fin n → Bool) (r : Fin m → Fin n) :
    val (reindex r (code p)) = val (code (p ∘ r)) := by
  suffices h : ∀ z : Behavior, val (reindex r (code p)) ≤ z ↔
      val (code (p ∘ r)) ≤ z from le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro z
  rw [reindex,dispatch_le,code_bound]
  simp only [code_bound,decide_eq_true_eq,Function.comp_apply]
  constructor
  · intro h j a
    exact h (r j) a j rfl
  rintro h _ a j rfl
  exact h j a

theorem apply_equal {x y : Term} (xs : Fin n → Term) (h : val x = val y) :
    val (dispatch x xs) = val (dispatch y xs) := by
  rw [dispatch,dispatch,spine_value,spine_value,h]

theorem read_equal {x y : Term} (k : Fin n) (h : val x = val y) :
    val (read x k) = val (read y k) := apply_equal _ h

theorem reindexed {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (p : Fin n → Bool) (r : Fin m → Fin n) (k : Fin m) :
    Proves s (.nle (read (reindex r (code p)) k) BOT) ↔ p (r k) = true := by
  rw [Head.exact i j,read_equal _ (permute p r),bit]
  rfl

end Table

/-! ## Compile any finite family of kernel probes into literal projections -/

namespace Table

variable {n m : Nat}

/-- Sampling explicitly invokes the host checker. -/
def run (check : Program → Program → Bool) (x : Program) : List Letter → Bool
  | [] => false
  | .inr g :: w => w.isEmpty && check x g
  | .inl f :: w => run check (f.fill x) w

variable (check : Program → Program → Bool)

theorem run_spec (x : Program) (w : List Letter) :
    run check x w = true ↔ ask (fun y g => check y g = true) x w := by
  induction w generalizing x with
  | nil => simp [run,ask]
  | cons a w ih =>
    cases a with
    | inl f => rw [run,ask,ih]
    | inr g => simp [run,ask]

def sample (ws : Fin n → List Letter) (x : Program) : Term :=
  code (fun i => run check x (ws i))

variable (ws : Fin n → List Letter) {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)

include j in
theorem sample_eq (x y : Program) :
    Proves s (.eq (sample check ws x) (sample check ws y)) ↔
      ∀ k, run check x (ws k) = run check y (ws k) := by
  rw [sample,sample,proved _ _ j,funext_iff]

include i j in
theorem sample_check (x : Program) (k : Fin n) :
    Proves s (.nle (read (sample check ws x) k) BOT) ↔
      ask (fun y g => check y g = true) x (ws k) :=
  (Table.check _ i j k).trans (run_spec _ _ _)

theorem shift (f : Frame) (zs : Fin m → List Letter) (r : Fin m → Fin n)
    (e : ∀ k, ws (r k) = .inl f :: zs k) (x : Program) :
    val (reindex r (sample check ws x)) = val (sample check zs (f.fill x)) := by
  rw [sample,permute,sample]
  congr 2
  funext k
  simp only [Function.comp_apply,e,run]

include i j in
theorem kernel_sample (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (x : Program) (k : Fin n) (g : Program) (e : ws k = [.inr g]) :
    Proves s (.nle
      (read (sample (fun p a => sig.replay env fuel depth a p) ws x) k) BOT) ↔
      sig.replay env fuel depth g x = true := by
  rw [sample_check _ _ i j,e,ask]
  simp

end Table

end Hstar.KernelQuote
