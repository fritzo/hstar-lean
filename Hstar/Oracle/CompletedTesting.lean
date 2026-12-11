module

public import Hstar.TestingLogic
import Hstar.Pair.JoinObstruction
public import Hstar.Oracle.CompletedConstants
import Hstar.Oracle.CompletedTypes

/-! # Testing laws for terms calling a completed constant -/

@[expose] public noncomputable section

namespace Hstar.Observation.OTerm

open Behavior TestingLogic

variable {ι : Sort*} {X : ι → Behavior}

local notation "I" => (Algebra.denote Term.identity : Behavior)

def testCast (s : OTerm) : OTerm := .app (.const testType) s

def andTerm (s t : OTerm) : OTerm := .app (.app (.const (Algebra.denote .testAnd)) s) t

def orTerm (s t : OTerm) : OTerm := .app (.app (.const (Algebra.denote .testOr)) s) t

def testedTerm (s t : OTerm) : OTerm := .app (.app (.const (Algebra.denote .s)) s) t

theorem osem_testCast_idem (s : OTerm) : osem X (testCast (testCast s)) = osem X (testCast s) :=
  osem_eq_of_forall_interp fun o => isClosure_testType.idempotent (interp o s)

theorem osem_and_distrib_or (s t u : OTerm) :
    osem X (andTerm (testCast s) (orTerm (testCast t) (testCast u))) =
      osem X (orTerm (andTerm (testCast s) (testCast t)) (andTerm (testCast s) (testCast u))) :=
  osem_eq_of_forall_interp fun o => testAnd_testOr (isTest_testType_apply (interp o s))
    (isTest_testType_apply (interp o t)) (isTest_testType_apply (interp o u))

theorem osem_or_distrib_and (s t u : OTerm) :
    osem X (orTerm (testCast s) (andTerm (testCast t) (testCast u))) =
      osem X (andTerm (orTerm (testCast s) (testCast t)) (orTerm (testCast s) (testCast u))) :=
  osem_eq_of_forall_interp fun o => testOr_testAnd (isTest_testType_apply (interp o s))
    (isTest_testType_apply (interp o t)) (isTest_testType_apply (interp o u))

theorem osem_and_assoc (s t u : OTerm) :
    osem X (andTerm (andTerm (testCast s) (testCast t)) (testCast u)) =
      osem X (andTerm (testCast s) (andTerm (testCast t) (testCast u))) :=
  osem_eq_of_forall_interp fun o => testAnd_assoc (isTest_testType_apply (interp o s))
    (isTest_testType_apply (interp o t)) (isTest_testType_apply (interp o u))

theorem osem_tested_apply (s t x : OTerm) :
    osem X (.app (testedTerm s t) x) = osem X (.app (.app s x) (.app t x)) :=
  osem_eq_of_forall_interp fun o => tested_apply (interp o s) (interp o t) (interp o x)

theorem osem_tested_pass [Nonempty ι] (hX : Directed (· ≤ ·) X) {s x : OTerm}
    (h : osem X (.app s x) = Completion.embed I) (t : OTerm) :
    osem X (.app (testedTerm s t) x) = osem X (.app t x) := by
  rw [osem_tested_apply]
  exact (osem_app_congr hX (h.trans (osem_const _).symm) rfl).trans
    (osem_eq_of_forall_interp fun o => Observation.Behavior.identity_apply (interp o (.app t x)))

theorem osem_guarded_elim [Nonempty ι] (hX : Directed (· ≤ ·) X) {s t u x : OTerm}
    (he : osem X (testedTerm s t) = osem X (testedTerm s u))
    (hp : osem X (.app s x) = Completion.embed I) : osem X (.app t x) = osem X (.app u x) :=
  (osem_tested_pass hX hp t).symm.trans ((osem_app_congr hX he rfl).trans (osem_tested_pass hX hp u))

theorem no_osem_negation [Nonempty ι] (hX : Directed (· ≤ ·) X) (n : OTerm) :
    ¬ (osem X (.app n (.const ⊥)) = Completion.embed I ∧
      osem X (.app n (.const I)) = Completion.embed ⊥) := by
  rintro ⟨h0, h1⟩
  have h : osem X (.app n (.const ⊥)) ≤ osem X (.app n (.const I)) :=
    osem_app_le hX le_rfl (osem_le_of_forall_interp fun _ => _root_.bot_le)
  rw [h0, h1, Completion.embed_le_iff] at h
  exact identity_ne_bot (le_bot_iff.mp h)

end Hstar.Observation.OTerm
