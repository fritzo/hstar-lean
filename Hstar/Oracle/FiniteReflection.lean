module

public import Hstar.Oracle.TablePrograms
import Hstar.Oracle.QueryPrograms

/-! # Finite realizations of the reflection compiler

Only application and fixed finite constants occur in the output when the
three parameters are finite. The quantifiers still range over the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Cut.OpenModel (FiniteTerm finite_embed)
open Shallow Generation
open Power (Ctx Pred)

private theorem finite_ap {x y : Completion} (hx : FiniteTerm x) (hy : FiniteTerm y) :
    FiniteTerm (app x y) := by
  obtain ⟨_,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  rw [app_embed]
  exact finite_embed _

theorem finitePrograms : ClosedPrograms FiniteTerm := ⟨finite_embed,finite_ap⟩

theorem finite_promote (n : ℕ) {f : Completion} (hf : FiniteTerm f) :
    FiniteTerm (promote n f) :=
  finitePrograms.promote_mem n hf

theorem finite_combine (n : ℕ) (b : Bool) {f g : Completion} (hf : FiniteTerm f)
    (hg : FiniteTerm g) : FiniteTerm (combine n b f g) :=
  finitePrograms.combine_mem n b hf hg

theorem finite_pad (k n : ℕ) {f : Completion} (hf : FiniteTerm f) :
    FiniteTerm (Query.pad k n f) :=
  finitePrograms.pad_mem k n hf

theorem finite_atRank {p : Query} (m : ℕ) (hp : FiniteTerm p.body) :
    FiniteTerm (p.atRank m) :=
  finitePrograms.atRank_mem m hp

theorem finite_meet {p q : Query} (hp : FiniteTerm p.body) (hq : FiniteTerm q.body) :
    FiniteTerm (p.meet q).body :=
  finitePrograms.meet_mem hp hq

theorem finite_neg {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.neg.body :=
  finitePrograms.neg_mem hp

theorem finite_imp {p q : Query} (hp : FiniteTerm p.body) (hq : FiniteTerm q.body) :
    FiniteTerm (p.imp q).body :=
  finitePrograms.imp_mem hp hq

theorem finite_exclude {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.exclude.body :=
  finitePrograms.exclude_mem hp

theorem finite_pull {p : Query} {f : Completion} (hp : FiniteTerm p.body) (hf : FiniteTerm f) :
    FiniteTerm (p.pull f).body :=
  finitePrograms.pull_mem hp hf

theorem finite_all {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.all.body :=
  finitePrograms.all_mem hp

theorem finite_over {p : Query} {e : Completion} (hp : FiniteTerm p.body) (he : FiniteTerm e) :
    FiniteTerm (p.over e).body :=
  finitePrograms.over_mem hp he

variable {z s k : Completion} {Γ : Ctx}
local notation "L" => Enumerated.language z s (Splits.fold k)

theorem finite_proj {a : Power.Base} (i : Power.Var Γ a) : FiniteTerm (proj L i) :=
  finitePrograms.field (z := z) (s := s) (k := k) (fieldProj i)

variable (hz : FiniteTerm z) (hs : FiniteTerm s) (hk : FiniteTerm k)
include hz hs hk

theorem finite_transNum : (a : Power.Term Γ .num) → FiniteTerm (transNum L a) :=
  finitePrograms.datumTerm_mem hz hs hk

/-- Every compiled formula has a finite spelling given finite constructors
and a finite case decoder. No semantic hypotheses on these programs are needed. -/
theorem finite_lower {Δ : Ctx} : (p : Pred Δ) → FiniteTerm (lower z s k p).body :=
  finitePrograms.lower_mem hz hs hk

theorem finite_translation (h : Splits z s k) (p : Pred Γ) :
    ∃ t : Term, ∀ (e : Completion) (ρ : Power.Env Γ), Splits.Matches z s k e ρ →
      (Holds (lower z s k p).rank (app (embed (Algebra.denote t)) e) ↔ Power.eval ρ p) := by
  obtain ⟨t,ht⟩ := finite_lower hz hs hk p
  refine ⟨t, fun e ρ he => ?_⟩
  rw [ht]
  exact lower_at h p he

end Hstar.Observation.Completion.Reflection
