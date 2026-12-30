module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteMeaning
import Hstar.Oracle.FiniteSemantics

/-! # Agreement with the ranked semantics for every formula
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Sequent
variable {a : Alphabet} (h : a.Valid)
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

open Power (Base Ctx Pred)
local notation "G" => Enumerated.language (value a.z) (value a.s) (Splits.fold (value a.k))
local notation "L" => Sequent.language (guardCell a)
local notation "R" => lower (value a.z) (value a.s) (value a.k)

theorem fold_at (f g : Program a) :
    run h ((B).foldWith (recursion a).fold f g) =
      (G).foldWith (Splits.fold (value a.k)) (run h f) (run h g) := by
  have u : run h (recursion a).fold = Splits.fold (value a.k) := value_fold a
  rw [Basis.foldWith,run_ap,run_ap,u]
  rfl

theorem add_at : run h (B).add = (G).add := by
  rw [(recursion a).iter.first,fold_at,run_i,run_dot,run_k]
  rfl

theorem mul_at : run h (B).mul = (G).mul := by
  rw [(recursion a).iter.second,fold_at,run_ap,run_k,add_at]
  rfl

variable {Γ : Ctx}

theorem proj_at {s : Base} (j : Power.Var Γ s) : run h (proj B j) = proj G j := by
  induction j with
  | here => exact run_hd h
  | there _ ih => rw [proj,proj,run_dot,run_tl,ih]; rfl

theorem term_at : (x : Power.Term Γ .num) → run h (transNum B x) = transNum G x
  | .var _ => by rw [transNum,transNum,proj_at]
  | .zero => by rw [transNum,transNum,Basis.zeroT,run_ap]; rfl
  | .succ x => by rw [transNum,transNum,Basis.succT,run_dot,term_at x]; rfl
  | .add x y => by
    rw [transNum,transNum,Basis.addT,run_bin,add_at,term_at x,term_at y]
    rfl
  | .mul x y => by
    rw [transNum,transNum,Basis.mulT,run_bin,mul_at,term_at x,term_at y]
    rfl

theorem context_at (Γ : Ctx) (e : Completion) :
    Sat h (context (guardCell a) Γ) e ↔ Fits (value a.z) (value a.s) Γ e := by
  induction Γ generalizing e with
  | nil => exact iff_true_intro (unit_at h e)
  | cons t Γ ih =>
    rw [context,meet_at,pull_at,pull_at,run_hd,run_tl,ih,Fits]
    cases t with
    | num => exact and_congr_left' (guard_at h _)
    | sets => exact and_congr_left' (iff_true_intro (unit_at h _))

/-- Agreement with the older compiler even outside the data context. -/
theorem translated {Γ : Ctx} : (p : Pred Γ) → ∀ e,
    Sat h ((L).translate p) e ↔ ((R) p).Accepts e
  | .eq x y,e => by
    rw [Language.translate,lower,Query.eq_at]
    change Sat h (Cell.eq _ _) e ↔ _
    rw [eq_at,term_at,term_at]
  | .mem x (.var i),e => by
    rw [Language.translate,Sequent.mem_eq,lower,Query.eq_at,subs_apply,bot_apply,
      zeros_at,term_at,proj_at]
  | .mem x (.name q),e => by
    rw [Language.translate,lower,Query.pull_at]
    change Sat h (Cell.pull _ _) e ↔ _
    rw [pull_at,Basis.plug,run_push,run_i,term_at,translated q]
  | .bot,e => by
    rw [Language.translate,Sequent.absurd_eq,lower,Query.eq_at,bot_apply,top_apply]
    exact iff_of_false (fail_at h _) (fun b => Behavior.bot_ne_top (embedding.injective b))
  | .meet p q,e => by
    rw [Language.translate,lower,Query.meet_at]
    change Sat h (Cell.meet _ _) e ↔ _
    rw [meet_at,translated p,translated q]
  | .imp p q,e => by
    rw [Language.translate,lower,Query.imp_at]
    change Sat h (arrow _ _) e ↔ _
    rw [arrow_at,translated p,translated q]
  | .all .num p,e => by
    rw [Language.translate,lower,Query.over_at _ (orbit_enumerates _ _) (Splits.selectable h.toSplits)]
    change Sat h (bound (guardCell a) _) e ↔ _
    simp only [bound_at,guard_at,translated p,Data]
  | .all .sets p,e => by
    rw [Language.translate,lower,Query.all_at]
    change Sat h (bound (trivialQ (Program a)) _) e ↔ _
    simp only [bound_at,unit_at,translated p,true_implies]

theorem exact_output (p : Pred Γ) {e : Completion} {ρ : Power.Env Γ}
    (he : Splits.Matches (value a.z) (value a.s) (value a.k) e ρ) :
    Sat h ((L).translate p) e ↔ Power.eval ρ p :=
  (translated h p e).trans (lower_at h.toSplits p he)

theorem closed {p : Pred []} (d : Power.Deriv .full p) (e : Completion) :
    Sat h ((L).translate p) e :=
  sound h (full a d) e (unit_at h _)

end Hstar.Observation.Completion.Reflection.Finite
