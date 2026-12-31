module

public import Hstar.KernelQuote.Context
public import Hstar.KernelQuote.Replay
public import Hstar.KernelQuote.Reindex

/-! # Compile any finite family of kernel probes into literal projections -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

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
