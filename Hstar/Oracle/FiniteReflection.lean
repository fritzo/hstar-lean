module

public import Hstar.Oracle.ReflectionArithmetic

/-! # Finite realizations of the reflection compiler

Only application and fixed finite constants occur in the output when the
three parameters are finite. The quantifiers still range over the completion.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Cut.OpenModel (FiniteTerm finite_embed)
open Shallow Generation
open Shallow.Basis (concrete)
open Power (Ctx Pred)

private theorem finite_ap {x y : Completion} (hx : FiniteTerm x) (hy : FiniteTerm y) :
    FiniteTerm (app x y) := by
  obtain ⟨_,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  rw [app_embed]
  exact finite_embed _

private theorem finite_comp {x y : Completion} (hx : FiniteTerm x) (hy : FiniteTerm y) :
    FiniteTerm (comp x y) := finite_ap (finite_ap (finite_embed _) hx) hy

private theorem finite_push {x y : Completion} (hx : FiniteTerm x) (hy : FiniteTerm y) :
    FiniteTerm (concrete.push x y) :=
  finite_ap (finite_ap (finite_embed _) (finite_comp (finite_embed _) hx)) hy

private theorem finite_hd : FiniteTerm concrete.hd :=
  finite_ap (finite_ap (finite_embed _) (finite_embed _)) (finite_embed _)

private theorem finite_tl : FiniteTerm concrete.tl :=
  finite_ap (finite_ap (finite_embed _) (finite_embed _))
    (finite_ap (finite_embed _) (finite_embed _))

local macro "finite_apps" : tactic =>
  `(tactic| with_reducible
    repeat' first
      | assumption
      | apply finite_embed
      | exact finite_hd
      | exact finite_tl
      | apply finite_push
      | apply finite_comp
      | apply finite_ap)

theorem finite_promote (n : ℕ) {f : Completion} (hf : FiniteTerm f) :
    FiniteTerm (promote n f) := by
  induction n generalizing f with
  | zero =>
    rw [promote]
    simp only [probe, pair, Horn.curryConsumer]
    finite_apps
  | succ n ih =>
    rw [promote]
    apply finite_ap
    · unfold Horn.curryConsumer
      finite_apps
    apply ih
    unfold uncurryAt
    finite_apps

private theorem finite_both {f g : Completion} (hf : FiniteTerm f) (hg : FiniteTerm g) :
    FiniteTerm (both f g) := by
  unfold both
  finite_apps

theorem finite_combine (n : ℕ) (b : Bool) {f g : Completion} (hf : FiniteTerm f)
    (hg : FiniteTerm g) : FiniteTerm (combine n b f g) := by
  induction n using Nat.strong_induction_on generalizing b f g with
  | h n ih =>
    match n, b with
    | 0, _ => exact finite_both hf hg
    | 1, false =>
      rw [combine, bothOne]
      apply finite_ap
      · unfold Horn.curryConsumer
        finite_apps
      apply finite_both
      · unfold checkTag
        apply finite_both <;> finite_apps
      unfold chooseBranch
      finite_apps
    | n + 1, true | n + 2, false =>
      rw [combine]
      apply finite_ap
      · unfold Horn.curryConsumer
        finite_apps
      apply ih _ (by omega)
      all_goals unfold uncurryAt; finite_apps

theorem finite_pad (k n : ℕ) {f : Completion} (hf : FiniteTerm f) :
    FiniteTerm (Query.pad k n f) := by
  induction k generalizing n f with
  | zero => exact hf
  | succ k ih => exact ih _ (finite_promote n hf)

theorem finite_atRank {p : Query} (m : ℕ) (hp : FiniteTerm p.body) :
    FiniteTerm (p.atRank m) := finite_pad _ _ hp

theorem finite_meet {p q : Query} (hp : FiniteTerm p.body) (hq : FiniteTerm q.body) :
    FiniteTerm (p.meet q).body :=
  finite_combine _ _ (finite_atRank _ hp) (finite_atRank _ hq)

theorem finite_neg {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.neg.body := finite_comp (finite_embed _) hp

theorem finite_imp {p q : Query} (hp : FiniteTerm p.body) (hq : FiniteTerm q.body) :
    FiniteTerm (p.imp q).body :=
  finite_combine _ _ (finite_atRank _ (finite_neg hp)) (finite_atRank _ hq)

theorem finite_exclude {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.exclude.body := by
  apply finite_ap _ hp
  unfold Horn.curryConsumer
  finite_apps

theorem finite_pull {p : Query} {f : Completion} (hp : FiniteTerm p.body) (hf : FiniteTerm f) :
    FiniteTerm (p.pull f).body := finite_comp hp hf

theorem finite_all {p : Query} (hp : FiniteTerm p.body) :
    FiniteTerm p.all.body := by
  unfold Query.all
  apply finite_exclude
  apply finite_pull (finite_neg hp)
  finite_apps

theorem finite_over {p : Query} {e : Completion} (hp : FiniteTerm p.body) (he : FiniteTerm e) :
    FiniteTerm (p.over e).body := by
  unfold Query.over
  apply finite_exclude
  apply finite_meet
  · simp only [Query.eq, Generation.guard, box]
    finite_apps
  apply finite_pull (finite_neg hp)
  finite_apps

variable {z s k : Completion} {Γ : Ctx}
local notation "L" => Enumerated.language z s (Splits.fold k)

theorem finite_proj {a : Power.Base} (i : Power.Var Γ a) : FiniteTerm (proj L i) := by
  induction i with
  | here => exact finite_hd
  | there i ih => exact finite_comp ih finite_tl

private theorem finite_fold (hk : FiniteTerm k) : FiniteTerm (Splits.fold k) := by
  unfold Splits.fold
  finite_apps

private theorem finite_add (hs : FiniteTerm s) (hk : FiniteTerm k) :
    FiniteTerm (L).add :=
  finite_ap (finite_ap (finite_fold hk) (finite_embed _)) (finite_comp (finite_embed _) hs)

private theorem finite_mul (hz : FiniteTerm z) (hs : FiniteTerm s) (hk : FiniteTerm k) :
    FiniteTerm (L).mul :=
  finite_ap (finite_ap (finite_fold hk) (finite_ap (finite_embed _) hz)) (finite_add hs hk)

private theorem finite_bin {a x y : Completion} (ha : FiniteTerm a) (hx : FiniteTerm x)
    (hy : FiniteTerm y) : FiniteTerm (concrete.bin a x y) :=
  finite_ap (finite_ap (finite_embed _) (finite_comp ha hx)) hy

variable (hz : FiniteTerm z) (hs : FiniteTerm s) (hk : FiniteTerm k)
include hz hs hk

theorem finite_transNum : (a : Power.Term Γ .num) → FiniteTerm (transNum L a)
  | .var i => by rw [transNum]; exact finite_proj (z := z) (s := s) (k := k) i
  | .zero => by rw [transNum]; exact finite_ap (finite_embed _) hz
  | .succ a => by rw [transNum]; exact finite_comp hs (finite_transNum a)
  | .add a b => by
    rw [transNum]
    exact finite_bin (finite_add (z := z) hs hk) (finite_transNum a) (finite_transNum b)
  | .mul a b => by
    rw [transNum]
    exact finite_bin (finite_mul hz hs hk) (finite_transNum a) (finite_transNum b)

/-- Every compiled formula has a finite spelling given finite constructors
and a finite case decoder. No semantic hypotheses on these programs are needed. -/
theorem finite_lower {Δ : Ctx} : (p : Pred Δ) → FiniteTerm (lower z s k p).body
  | .eq a b => by
    rw [lower]
    exact finite_push (finite_transNum hz hs hk a) (finite_transNum hz hs hk b)
  | .mem a (.var i) => by
    rw [lower]
    exact finite_push
      (finite_ap (finite_ap (finite_embed _) (finite_proj (z := z) (s := s) (k := k) i))
        (finite_transNum hz hs hk a))
      (finite_embed _)
  | .mem a (.name p) => by
    rw [lower]
    exact finite_pull (finite_lower p) (finite_push (finite_transNum hz hs hk a) (finite_embed _))
  | .bot => by rw [lower]; exact finite_push (finite_embed _) (finite_embed _)
  | .meet p q => by rw [lower]; exact finite_meet (finite_lower p) (finite_lower q)
  | .imp p q => by rw [lower]; exact finite_imp (finite_lower p) (finite_lower q)
  | .all .num p => by
    rw [lower]
    apply finite_over (finite_lower p)
    unfold orbit Orbit.shift box
    finite_apps
  | .all .sets p => by rw [lower]; exact finite_all (finite_lower p)

theorem finite_translation (h : Splits z s k) (p : Pred Γ) :
    ∃ t : Term, ∀ (e : Completion) (ρ : Power.Env Γ), Splits.Matches z s k e ρ →
      (Holds (lower z s k p).rank (app (embed (Algebra.denote t)) e) ↔ Power.eval ρ p) := by
  obtain ⟨t,ht⟩ := finite_lower hz hs hk p
  refine ⟨t, fun e ρ he => ?_⟩
  rw [ht]
  exact lower_at h p he

end Hstar.Observation.Completion.Reflection
