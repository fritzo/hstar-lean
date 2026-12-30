module

public import Hstar.Oracle.FormalAction
import Hstar.Oracle.RankedSound

/-! # Soundness with syntactic conversions

Every rule, including formation and table certification, transports
to the ranked calculus. Only the final soundness theorem needs the
decoder equations.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Formal
open Power (Base Ctx Pred)
open Shallow Generation

variable {z s k : Program}
local notation "F" => basis z s k
local notation "G" => Enumerated.language (run z) (run s) (Splits.fold (run k))
local notation "L" => language z s k
local notation "R" => ranked (run z) (run s) (run k)
local notation "E" => Layout.eval z s k
local notation "W" => Splits.fold (run k)

variable {Γ : Ctx} {a : Base} {x : Program} {p : Layout}

def binary (d : Binary F (fold k) x) : Binary G W (run x) := by
  induction d with
  | ignore => rw [dot_at,k_at,next_at]; exact .ignore
  | iterate _ i => rw [fold_at,i_at]; exact .iterate i
  | start _ i => rw [fold_at,ap_at,k_at,seed_at]; exact .start i

def datum (d : Datum F (fold k) Γ x) : Datum G W Γ (run x) := by
  induction d with
  | here => rw [hd_at]; exact .here
  | skip _ i => rw [dot_at,tl_at]; exact .skip i
  | seed => rw [zero_at]; exact .seed
  | next _ i => rw [succ_at]; exact .next i
  | binary h _ _ i j => rw [bin_at]; exact .binary (binary h) i j

def arg (d : Arg F (fold k) Γ a x) : Arg G W Γ a (run x) := by
  cases a with
  | num => exact datum (z := z) (s := s) (k := k) (Γ := Γ) (x := x) d
  | sets => exact ()

def field (d : Field F x) : Field G (run x) := by
  induction d with
  | hd => rw [hd_at]; exact .hd
  | tail _ i => rw [dot_at,tl_at]; exact .tail i

def table {n : ℕ} {v : Bool} (d : Table L (fold k) Γ n p v) :
    Table R W Γ n (E p) v := by
  induction d with
  | test h d => rw [mem_at]; exact .test (field h) (datum d)
  | empty =>
    simp only [Language.absurd,eq_at,ap_at,k_at,top_at,bot_at]
    exact .empty
  | compare h d => rw [eq_at]; exact .compare (datum h) (datum d)
  | flip _ i => exact .flip i
  | both _ _ i j => rw [meet_at]; exact .both i j
  | refute _ _ i j => rw [imp_at]; exact .refute i j
  | scan _ i => rw [bind_at]; exact .scan i

def interpret {A : Ctx → Layout → Type} {D : Ctx → Query → Type}
    (permit : ∀ {Δ q}, A Δ q → D Δ (E q))
    (d : Proof L (fold k) A Γ p) : Proof R W D Γ (E p) := by
  induction d with
  | k p q => simp only [imp_at]; exact .k _ _
  | dist => simp only [imp_at]; exact .dist _ _ _
  | dne => simp only [imp_at,neg_at]; exact .dne _
  | pair => simp only [imp_at,meet_at]; exact .pair _ _
  | left => simp only [imp_at,meet_at]; exact .left _ _
  | right => simp only [imp_at,meet_at]; exact .right _ _
  | mp _ _ i j => rw [imp_at] at i; exact .mp i j
  | inst p d => rw [imp_at,bind_at,pull_at,plug_at]; exact .inst _ (arg d)
  | distribute => simp only [imp_at,bind_at]; exact .distribute _ _ _
  | vac => rw [imp_at,bind_at,pull_at,tl_at]; exact .vac _ _
  | gen _ i => rw [bind_at]; exact .gen i
  | refl => rw [eq_at]; exact .refl _
  | replace =>
    simp only [imp_at,eq_at,pull_at,plug_at]
    exact .replace _ _ _
  | apart => rw [neg_at,eq_at,succ_at,zero_at]; exact .apart _
  | cancel => simp only [imp_at,eq_at,succ_at]; exact .cancel _ _
  | foldSeed =>
    simp only [eq_at,bin_at,fold_at,zero_at,dot_at]
    exact .foldSeed _ _ _
  | foldNext =>
    simp only [eq_at,bin_at,fold_at,succ_at]
    exact .foldNext _ _ _ _
  | induct => rw [induct_at]; exact .induct _
  | collect c => rw [collect_at]; exact .collect (permit c)

theorem sound (h : Splits (run z) (run s) (run k))
    (d : Proof L (fold k) Unrestricted Γ p)
    {e : Completion} (he : Fits (run z) (run s) Γ e) : (E p).Accepts e :=
  full_sound h (interpret (D := Unrestricted) (fun _ => ()) d) he

variable (z s k)

def realizeArithmetic {q : Pred Γ} (d : Power.Deriv .arithmetic q) :
    Proof R W (ByTable R W) Γ (lower (run z) (run s) (run k) q) := by
  rw [← exact_output]
  exact interpret (A := ByTable L (fold k)) (D := ByTable R W) (fun c => table c) (arithmetic z s k d)

def realizeFull {q : Pred Γ} (d : Power.Deriv .full q) :
    Proof R W Unrestricted Γ (lower (run z) (run s) (run k) q) := by
  rw [← exact_output]
  exact interpret (D := Unrestricted) (fun _ => ()) (compile z s k d)

end Hstar.Observation.Completion.Reflection.Formal
