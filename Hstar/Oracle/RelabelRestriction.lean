module

public import Hstar.Oracle.RelabelOn
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Three equations certify a substitution into an equalizer -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
open DataTerms (value value_app)

open TraceTest (Observes pre)
variable {X : Set Completion} {r u v a b t : Completion}

def into (r u a b : Completion) := NaturalOn r u ∧ r •ₐ (u •ₐ a) = r •ₐ (u •ₐ b)

def Equalizer (a b : Completion) := {x : Completion | a •ₐ x = b •ₐ x}

theorem typed (h : Observes X r) :
    into r u a b ↔ NaturalOn r u ∧ Set.MapsTo (app (u •ₐ I)) X (Equalizer a b) := by
  rw [into,h.eq]
  apply and_congr_right
  intro i
  exact forall_congr' fun x => forall_congr' fun j => by
    rw [(character h).mp i x j a,(character h).mp i x j b]
    rfl

theorem reflects (h : Observes X r) (i : NaturalOn r u) (j : NaturalOn r v) :
    r ○ u ≤ r ○ v ↔ r •ₐ (u •ₐ I) ≤ r •ₐ (v •ₐ I) := by
  constructor
  · intro k
    have w := app_mono k (le_refl I)
    rwa [comp_apply,comp_apply] at w
  intro k
  apply le_of_app_le
  intro f
  rw [comp_apply,comp_apply,h _ _]
  intro x m
  rw [(character h).mp i x m,(character h).mp j x m]
  exact app_mono le_rfl ((h _ _).mp k x m)

theorem compile (h : Observes X r) :
    into r (C •ₐ B •ₐ t) a b ↔ Set.MapsTo (app t) X (Equalizer a b) := by
  rw [typed h,and_iff_right (reindex_on h _),pre]
  exact forall_congr' fun x => forall_congr' fun _ => by rw [comp_apply,identity_apply]

theorem transfer (h : Observes X r) (i : into r u a b) (p q : Completion)
    (k : ∀ x ∈ Equalizer a b, p •ₐ x ≤ q •ₐ x) :
    r •ₐ (u •ₐ p) ≤ r •ₐ (u •ₐ q) := by
  apply (h _ _).mpr
  intro x j
  rw [(character h).mp i.1 x j p,(character h).mp i.1 x j q]
  exact k _ (((typed h).mp i).2 j)

end Hstar.Observation.Completion.Relabel
