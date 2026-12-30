module

public import Hstar.Oracle.WorkAlias
import Hstar.Oracle.AuditPrograms

/-! # A shared environment for an arbitrary number of program variables
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat
open Formal (first second pointwise)
open Hstar.Algebra
open Delta (Program code red)
open Audit (act compose shared fst_at snd_at open_base)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "v(" x ")" => (Algebra.denote x : Audit.Open)
local notation "E" => Expr ℕ

def slot : ℕ → Term
  | 0 => first
  | i + 1 => slot i ◆ second

def pack : ℕ → (ℕ → Term) → Term
  | 0, _ => Term.identity
  | n + 1, σ => Term.pair ▹ σ 0 ▹ pack n (fun i => σ (i + 1))

def point : E → Term
  | .var i => slot i
  | .const x => K ▹ x
  | .app f x => pointwise (point f) (point x)

theorem lookup (σ : ℕ → Term) (i n : ℕ) (h : i < n) :
    v(slot i) ⬝ v(pack n σ) = v(σ i) := by
  induction i generalizing n σ with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [slot,pack,act,act,fst_at]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [slot,pack,compose,act,act,snd_at]
      exact ih _ n (by omega)

theorem point_at (σ : ℕ → Term) {n : ℕ} (e : E) (h : Alias.width e ≤ n) :
    v(point e) ⬝ v(pack n σ) = v(e.eval σ) := by
  induction e with
  | var i => exact lookup σ i n h
  | const x => rw [point,act,Algebra.k_apply,Expr.eval]
  | app f x a b =>
    rw [Alias.width,max_le_iff] at h
    rw [point,shared,a h.1,b h.2,Expr.eval,act]

theorem specialize (σ : ℕ → Term) {n : ℕ} (e : E) (h : Alias.width e ≤ n) :
    code (point e ◆ (K ▹ pack n σ)) = code (K ▹ e.eval σ) := by
  apply red.beta
  apply open_base.ext
  intro x
  rw [compose,act,Algebra.k_apply,point_at _ _ h,act,Algebra.k_apply]

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
