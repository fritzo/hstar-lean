module

public import Hstar.Oracle.NatGuard
import Hstar.Oracle.Total
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.CallbackObservations
public import Hstar.Church.TreeRepair

/-! # The Scott experiment reflects the order on the entire Church cast -/

@[expose] public noncomputable section

namespace Hstar.ChurchNumeral
open Observation (Behavior)
open Observation.Behavior
open SystemF.Certificate (val church toChurch fromChurch)
open PartrecCompiler (recC_apply recF_unfold recK recF)
open ClosedLambda

local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "R" => (Algebra.denote Term.inr : Behavior)
local notation "STEP" => app K (val successor)

theorem from_apply (c : Behavior) : app fromChurch c = app (app c R) K := by
  rw [fromChurch, Observation.Behavior.comp_apply]
  change app (box K) (app (box R) c) = _
  rw [box_apply, box_apply]

theorem to_unfold (x : Behavior) :
    app toChurch x = app (app x (church 0)) (app (app recK STEP) (recF (church 0) STEP)) := by
  rw [toChurch, recC_apply, recF_unfold]

theorem to_inr (x : Behavior) : app toChurch (app R x) = app (val successor) (app toChurch x) := by
  rw [to_unfold, show app R x = inr x from rfl, inr_apply]
  unfold recK
  beta
  change app (app STEP x) (app (recF (church 0) STEP) x) = _
  rw [Observation.Behavior.k_apply, toChurch, recC_apply]

theorem Tree.fold (t : Tree) (h x : Behavior) :
    app (app (app toChurch (t.value R K)) h) x = t.value h x := by
  induction t with
  | zero =>
    rw [value_zero, value_zero, to_unfold, Observation.Behavior.k_apply]
    exact SystemF.Certificate.run_zero _ _
  | succ t ih =>
    rw [value_succ, value_succ, to_inr]
    exact (successor_apply _ _ _).trans (congrArg (app h) ih)
  | join a b ha hb =>
    rw [value_join, value_join, to_unfold, sup_app, sup_app, sup_app, sup_app]
    rw [to_unfold] at ha hb
    rw [ha, hb]
  | bot => rw [value_bot, value_bot, to_unfold, bot_apply, bot_apply, bot_apply, bot_apply]
  | top => rw [value_top, value_top, to_unfold, top_apply, top_apply, top_apply, top_apply]

theorem Tree.roundtrip (t : Tree) :
    app toChurch (app fromChurch (t.term.denote Fin.elim0)) = t.term.denote Fin.elim0 := by
  apply ext
  intro h
  apply ext
  intro x
  rw [from_apply, term_apply, term_apply]
  exact t.fold h x

def round := Algebra.comp toChurch fromChurch

theorem covered_round {c : Behavior} (hc : TreeCover c) : app round c = c := by
  have e (t : Tree) : app round (t.term.denote Fin.elim0) = t.term.denote Fin.elim0 :=
    (Observation.Behavior.comp_apply _ _ _).trans t.roundtrip
  apply le_antisymm
  · apply le_of_context_ne_bot
    intro q hq
    let d : Observation.Context := q.compose (.appRight (.ofTerm (termOf round)) .hole)
    have hd (x : Behavior) : d.act x = q.act (app round x) := by
      rw [Observation.Context.act_compose]
      change q.act (app (ofCode (.ofTerm (termOf round))) x) = _
      rw [← denote_eq, denote_termOf]
    obtain ⟨t,ht,ho⟩ := hc d (by rwa [hd])
    rw [hd, e] at ho
    exact fun h => ho (le_antisymm ((q.act_mono ht).trans_eq h) _root_.bot_le)
  apply le_of_context_ne_bot
  intro q hq
  obtain ⟨t,ht,ho⟩ := hc q hq
  have hle := app_mono (le_refl round) ht
  rw [e] at hle
  exact fun h => ho (le_antisymm ((q.act_mono hle).trans_eq h) _root_.bot_le)

theorem numeral_eq_church (n : ℕ) :
    (numeral n).term.denote Fin.elim0 = church n := by
  induction n with
  | zero =>
    apply ext
    intro f
    apply ext
    intro x
    rw [Tree.term_apply]
    exact (SystemF.Certificate.run_zero f x).symm
  | succ n ih =>
    apply ext
    intro f
    apply ext
    intro x
    rw [Tree.term_apply, church, ← ih]
    change Tree.value (.succ (numeral n)) f x = _
    rw [Tree.value_succ, show val successor = Algebra.denote successor from rfl,
      successor_apply, Tree.term_apply]
    rfl

theorem raw_church (n : ℕ) : app raw (church n) = church n := by
  rw [← numeral_eq_church]
  exact Tree.raw_fixes _

end Hstar.ChurchNumeral

namespace Hstar.Observation.Completion.Church
open ChurchNumeral
open SystemF.Certificate (val church toChurch fromChurch)
local notation "N" => embed raw
local notation "D" => embed fromChurch
local notation "E" => embed toChurch
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)

theorem decode_apply (c : Completion) : app D c = app (app c R) K := by
  approximate_completion
  exact from_apply _

theorem roundtrip (c : Completion) : app E (app D (app N c)) = app N c := by
  approximate_completion
  exact (Behavior.comp_apply _ _ _).symm.trans (covered_round (treeOutputCover _))

theorem reflect {a b : Completion} (ha : app N a = a) (hb : app N b = b) :
    app (app a R) K ≤ app (app b R) K ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => app_mono (app_mono h le_rfl) le_rfl⟩
  rw [← decode_apply, ← decode_apply] at h
  have ea := roundtrip a
  have eb := roundtrip b
  rw [ha] at ea
  rw [hb] at eb
  exact ea.ge.trans ((app_mono le_rfl h).trans_eq eb)

open TestingLogic.Testable (natType natTest)
open PartrecCompiler (num)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "G" => embed natGuard

/-- An exact criterion for a single numeral, including the count. -/
theorem exact_iff (c : Completion) (n : ℕ) :
    app N c = c ∧ app (app c R) K = embed (num n) ↔ c = embed (church n) := by
  rw [← decode_apply]
  constructor
  · rintro ⟨hc,hd⟩
    have h := roundtrip c
    rwa [hc, hd, app_embed, SystemF.Certificate.toChurch_num, eq_comm] at h
  rintro rfl
  rw [app_embed, app_embed, raw_church, SystemF.Certificate.fromChurch_num]
  exact ⟨rfl,rfl⟩

theorem scott_iff (x : Completion) :
    app (embed natType) x = x ∧ app (embed natTest) x = I ↔ ∃ n, x = embed (num n) := by
  simp only [← Reach.numeral_eq]
  exact GuardedExport.Ty.completed_total_iff .nat x

/-- Three equations characterize precisely the ordinary finite numerals. -/
theorem numeral_iff (c : Completion) :
    app N c = c ∧ app (embed natType) (app D c) = app D c ∧ app (embed natTest) (app D c) = I ↔
      ∃ n, c = embed (church n) := by
  simp only [scott_iff, decode_apply, ← exact_iff c]
  exact ⟨fun ⟨h,n,hn⟩ => ⟨n,h,hn⟩, fun ⟨n,h,hn⟩ => ⟨h,n,hn⟩⟩

theorem relational_iff (c : Behavior) :
    SystemF.Certificate.interp Fin.elim0 SystemF.Certificate.natTy c c ↔
      app N (embed c) = embed c ∧ app (embed natType) (app D (embed c)) = app D (embed c) ∧
        app (embed natTest) (app D (embed c)) = I := by
  rw [SystemF.Certificate.natural_iff, numeral_iff]
  exact exists_congr fun n => ⟨fun h => congrArg embed h.1, fun h =>
    ⟨embedding.injective h,embedding.injective h⟩⟩

/-- Fold arbitrary input numerals and guard only at the edge. -/
def guard (f : Completion) := app G (comp f E)

theorem guard_le (f g : Completion) : guard f ≤ guard g ↔
    ∀ n, app f (embed (church n)) ≤ app g (embed (church n)) := by
  simp only [guard, natGuard_le, comp_apply, app_embed, SystemF.Certificate.toChurch_num]

theorem guard_eq (f g : Completion) : guard f = guard g ↔
    ∀ n, app f (embed (church n)) = app g (embed (church n)) := by
  simp only [le_antisymm_iff, guard_le, forall_and]

def Total (f : Completion) :=
  guard (comp N f) = guard f ∧
  guard (comp (embed natType) (comp D f)) = guard (comp D f) ∧
  guard (comp (embed natTest) (comp D f)) = guard (app K I)

theorem total_iff (f : Completion) : Total f ↔
    ∀ n, ∃ m, app f (embed (church n)) = embed (church m) := by
  simp only [Total, guard_eq, comp_apply, k_apply, ← numeral_iff, forall_and]

open SystemF SystemF.Certificate in
theorem erased_total {t : Tm 0 0} (h : HasType Fin.elim0 t (.arr natTy natTy)) :
    Total (embed (close (val (erase t)))) := by
  apply (total_iff _).mpr
  intro n
  obtain ⟨m,hm⟩ := (translate h).total n
  exact ⟨m, (app_embed _ _).trans (congrArg embed hm)⟩

end Hstar.Observation.Completion.Church
