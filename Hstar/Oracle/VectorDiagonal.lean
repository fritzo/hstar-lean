module

public import Hstar.Oracle.VectorReadout
public import Hstar.Oracle.Profile
import Hstar.Oracle.StreamMaps
import Hstar.Oracle.VectorDiscrete
import Hstar.Oracle.VectorTotalApprox

/-! # A diagonal Lean family escaping all finite programs with a specified completed parameter -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k

open StreamOrder (bit bit_separated)
open Classical in
/-- The definition uses semantic equality. It supplies no decision algorithm. -/
def diagonal (d : ℕ → Completion) (n : ℕ) :=
  decide (value project •ₐ d n •ₐ size n = bit false)

theorem misses (d : ℕ → Completion) (n : ℕ) :
    ¬ Runs bit bit (d n) (repeats (diagonal d)) := by
  classical
  intro h
  have v := recover h n
  by_cases j : value project •ₐ d n •ₐ size n = bit false
  · have u : diagonal d n = true := decide_eq_true j
    have k := bit_separated.injective (j.symm.trans v)
    rw [u] at k
    cases k
  have u : diagonal d n = false := decide_eq_false j
  exact j (v.trans (congrArg bit u))

def relativeFamily (o : Completion) :=
  repeats (diagonal (fun i => embed (Profile.val i) •ₐ o))

theorem escapes (o : Completion) (t : Term) :
    ¬ Runs bit bit (value t •ₐ o) (relativeFamily o) := by
  obtain ⟨n,h⟩ := Profile.onto (Algebra.denote t)
  have j := misses (fun i => embed (Profile.val i) •ₐ o) n
  change ¬ Runs bit bit (embed (Profile.val n) •ₐ o) (relativeFamily o) at j
  rw [h] at j
  exact j

theorem no_term (o : Completion) (t : Term) :
    ¬ Runs bit bit (value t) (relativeFamily o) := by
  have j := escapes o (K ▹ t)
  rwa [value_app,vk] at j

theorem partial_necessary (o : Completion) (t : ℕ → Term)
    (h : Runs bit bit (⨆ n, value (t n)) (relativeFamily o)) (i : ℕ) :
    ¬ ∃ G, Runs bit bit (value (t i)) G := by
  rintro ⟨G,v⟩
  have j := rigid v h (le_iSup (fun n => value (t n)) i)
  exact no_term o _ (j ▸ v)

theorem approximated (o : Completion) :
    (∀ t, ¬ Runs bit bit (value t •ₐ o) (relativeFamily o)) ∧
    (∃ t : ℕ → Term, Monotone (fun n => value (t n)) ∧
      Runs bit bit (⨆ n, value (t n)) (relativeFamily o)) ∧
    (∀ n, ∃ t : Term, (∃ G, Runs bit bit (value t) G) ∧ ∀ i < n, ∀ x : Vector Bool i,
      value t •ₐ size i •ₐ name bit x = name bit (relativeFamily o i x)) := by
  refine ⟨escapes o,⟨slice (rows (relativeFamily o)),growing _,?_⟩,bounded _⟩
  rw [limit]
  exact realizes _

end Hstar.Observation.Completion.ScottData.LeanVec
