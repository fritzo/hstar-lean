module

public import Hstar.Oracle.RankedQueries
public import Hstar.Oracle.GeneratedSemantics
import Hstar.Oracle.CompletedOrder

/-! # Full second-order truth by iterated exclusion

Compile an open formula to a single program and an external level.
The judgment does not inspect the syntax of the source formula.
Quantification over sets uses arbitrary completed arguments.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete push_at)
open Power (Ctx Pred Env)
local notation "S" => embed (Algebra.denote Term.s)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable (z s k : Completion)
local notation "L" => Enumerated.language z s (Splits.fold k)

/-- A membership test against a comprehension substitutes the argument.
Only variables need the representation of sets by zero tests. -/
def lower : {Γ : Ctx} → Pred Γ → Query
  | _, .eq a b => .eq (transNum L a) (transNum L b)
  | _, .mem a (.var i) => .eq (app (app S (proj L i)) (transNum L a)) BOT
  | _, .mem a (.name p) => (lower p).pull (concrete.push (transNum L a) I)
  | _, .bot => .eq BOT TOP
  | _, .meet p q => (lower p).meet (lower q)
  | _, .imp p q => (lower p).imp (lower q)
  | _, .all .num p => (lower p).over (orbit z s)
  | _, .all .sets p => (lower p).all

variable {z s k}

theorem lower_at (h : Splits z s k) {Γ : Ctx} : (p : Pred Γ) → {e : Completion} → {ρ : Env Γ} →
    Splits.Matches z s k e ρ → ((lower z s k p).Accepts e ↔ Power.eval ρ p)
  | .eq a b, _, _, he => by
    rw [lower, Query.eq_at, h.eval_term he, h.eval_term he, h.injective.eq_iff]
    rfl
  | .mem a (.var i), _, _, he => by
    rw [lower, Query.eq_at, subs_apply, bot_apply, h.eval_term he, he.sets]
    rfl
  | .mem a (.name q), _, _, he => by
    rw [lower, Query.pull_at, push_at, identity_apply, h.eval_term he]
    exact lower_at h q (he.num _)
  | .bot, _, _, _ => by
    rw [lower, Query.eq_at, bot_apply, top_apply]
    exact iff_of_false (fun eq => Behavior.bot_ne_top (embedding.injective eq)) id
  | .meet p q, _, _, he => by
    rw [lower, Query.meet_at, lower_at h p he, lower_at h q he]
    rfl
  | .imp p q, _, _, he => by
    rw [lower, Query.imp_at, lower_at h p he, lower_at h q he]
    rfl
  | .all .num p, _, _, he => by
    rw [lower, Query.over_at _ (orbit_enumerates z s) h.selectable, Power.eval]
    constructor
    · exact fun allN n => (lower_at h p (he.num n)).mp (allN _ ⟨n,rfl⟩)
    rintro allN _ ⟨n,rfl⟩
    exact (lower_at h p (he.num n)).mpr (allN n)
  | .all .sets p, _, _, he => by
    rw [lower, Query.all_at, Power.eval]
    constructor
    · intro allS t
      obtain ⟨x,hx⟩ := h.represent t
      rw [← hx]
      exact (lower_at h p (he.set x)).mp (allS x)
    exact fun allS x => (lower_at h p (he.set x)).mpr (allS _)

theorem lower_iff_valid (h : Splits z s k) (p : Pred []) (e : Completion) :
    (lower z s k p).Accepts e ↔ Basis.Valid (transPred L p) := by
  rw [h.faithful]
  exact lower_at h p ⟨(fun i => nomatch i), (fun i => nomatch i)⟩

theorem lower_sound (h : Splits z s k) {p : Pred []} (d : Power.Deriv .full p) (e : Completion) :
    (lower z s k p).Accepts e :=
  (lower_iff_valid h p e).mpr (Splits.translation Splits.uniform_valid h d)

end Hstar.Observation.Completion.Reflection
