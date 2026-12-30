module

public import Hstar.Oracle.FiniteSemantics
public import Hstar.Oracle.FixRespect
import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Validity of fixed point induction for equality on a family
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Sequent Reflection.Finite
open Shallow.Basis (hd_pair tl_pair)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "S" => embed (Algebra.denote Term.s)
variable {a : Alphabet} (h : a.Valid)
local notation "U" => Program a
local notation "Q" => Cell (Program a)

theorem respects_at (p : Q) (u v : U) (t : Completion) :
    Sat h (respects p u v) t ↔
      ∀ x, Sat h p x → app t (app (run h u) x) = app t (app (run h v) x) := by
  have entail {x y : Q} (k : ∀ q, Implies h q x ↔ Implies h q y) :
      Sat h x t ↔ Sat h y t :=
    ⟨(k x).mp (fun _ m => m) t,(k y).mpr (fun _ m => m) t⟩
  rw [entail (fun q => respects_iff (model h).toCore p q u v),bound_at]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  simp only [eq_at,run_sub,run_dot,run_hd,run_tl]
  change app (app (app S _) _) _ = app (app (app S _) _) _ ↔ _
  rw [subs_apply,subs_apply,comp_apply,comp_apply,hd_pair,tl_pair]

private theorem limit_le {b x y : Completion}
    (d : ∀ n, app (iter b n) x = app (iter b n) y) :
    app (app Y b) x ≤ app (app Y b) y := by
  rw [← Generation.box_at]
  apply app_Y_le
  intro n
  rw [Generation.box_at,d]
  exact app_mono (iter_le ..) le_rfl

/-- Least fixed point induction needs only a fixed family of pairs,
with no regularity assumption on the selecting predicate. -/
theorem least {P : Completion → Prop} {u v b : Completion}
    (step : ∀ t, (∀ x, P x → app t (app u x) = app t (app v x)) →
      ∀ x, P x → app (app b t) (app u x) = app (app b t) (app v x))
    (x : Completion) (hx : P x) :
    app (app Y b) (app u x) = app (app Y b) (app v x) := by
  have stage (n : ℕ) : ∀ z, P z → app (iter b n) (app u z) = app (iter b n) (app v z) := by
    induction n with
    | zero =>
      intro z _
      rw [iter,bot_apply,bot_apply]
    | succ n ih => exact step _ ih
  exact le_antisymm (limit_le fun n => stage n x hx) (limit_le fun n => (stage n x hx).symm)

/-- Every guard rank is allowed. -/
theorem valid : Rule (Implies h) (code a .leastFixedPoint) := by
  intro p u v b step x hx
  rw [eq_at,run_dot,run_dot,run_ap,run_code,comp_apply,comp_apply]
  refine least (P := Sat h p) ?_ x hx
  intro t d
  exact (respects_at h p u v _).mp
    ((pull_at ..).mp (step t ((respects_at h p u v t).mpr d)))

end Hstar.Observation.Completion.Reflection.FixRespect
