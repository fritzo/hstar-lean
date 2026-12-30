module

public import Hstar.Oracle.SamplingProjection
import Hstar.Oracle.OrbitData
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.LoopStream
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.LoopAgreement

/-! # The callback stream is a pointwise restriction with the exact orbit as domain
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite (Alphabet)
open DataTerms Generation
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

open Samples Shallow
variable {a : Alphabet} (h : a.OrbitValid)
local notation "R" => value (tape a)
local notation "Z" => value a.z
local notation "N" => value a.s

theorem tape_value : R = app (app (value (scan a.k)) Z) N := by
  rw [tape,value_app,value_app]

theorem output (f x : Completion) :
    app (app R f) x = app (app (app (value a.k) x) (app f Z)) (app R (comp f N)) := by
  rw [tape_value]
  exact stream_at a.k _ _ _ _

include h

theorem read_at (f : Completion) (n : ℕ) :
    app (app R f) (run Z N n) = app f (run Z N n) := by
  induction n generalizing f with
  | zero => rw [run,output,h.seed,k_apply]
  | succ n ih =>
    have e (x u v : Completion) : app (app (app (embed (Algebra.denote Term.inr)) x) u) v = app v x := by
      let _ := algebra
      have p := Audit.inj x u v
      rw [denote] at p
      exact p
    rw [run,output,h.toOrbitSplit.atNext,e,ih,comp_apply]

theorem restricts : Guards (fun x => ∃ n, run Z N n = x) R := by
  intro f g
  constructor
  · rintro e _ ⟨n,rfl⟩
    rw [← read_at h f n,← read_at h g n]
    exact app_mono e le_rfl
  intro d
  have e : Agree Z N (f ⊔ g) g := by
    intro i
    rw [sup_app,sup_eq_right.mpr (d _ ⟨i,rfl⟩)]
  rw [tape_value,← e.stream a.k]
  exact app_mono le_rfl le_sup_left

theorem restriction : Restriction R :=
  sufficient (restricts h) (by rintro _ ⟨n,rfl⟩; exact domain_iff.mpr fun f => read_at h f n)

theorem recognizes (x : Completion) : Domain R x ↔ ∃ i, run Z N i = x := by
  refine ⟨fun d => ?_,by rintro ⟨i,rfl⟩; exact domain_iff.mpr fun f => read_at h f i⟩
  apply (h.toOrbitSplit.recognizes x).mp
  let t := Finite.fixedTest (value a.k)
  let p := diagonal (guard (orbit Z N)) t
  change Reads (guard (orbit Z N)) (app t x) x
  apply (diagonal_domain _ _ _).mp
  apply domain_iff.mpr
  intro f
  have e : Agree Z N (app p f) f := by
    intro i
    apply domain_iff.mp
    apply (diagonal_domain _ _ _).mpr
    exact (h.toOrbitSplit.recognizes _).mpr ⟨i,rfl⟩
  have u := e.stream a.k
  rw [← tape_value] at u
  rw [← domain_iff.mp d (app p f),u,domain_iff.mp d]

theorem observe_iff (x : Completion) :
    app (value (stream a).observer) x = app box x ↔ ∃ i, run Z N i = x := by
  rw [stream,value_app]
  exact recognizes h x

end Loop

end Hstar.Observation.Completion.Reflection
