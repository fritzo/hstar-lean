module

public import Hstar.Oracle.RankFoldReader
import Hstar.Oracle.UnaryHomEntries
import Hstar.Oracle.SeededProof
import Hstar.Oracle.RankFoldMap

/-! # Semantic validation of data as ranks

The data test need not identify the tested program with a particular
datum in the ground quotient. Map to a semantic quotient first. Every
accepted program there supplies a genuine Church numeral.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Board.Unary (Hom key)
open Reflection.Finite (Alphabet Program code)
open DataTerms (value)
open LocalData (tags tags_valid term guardQ)
open Seeded.Ground (setup valid)
open Reflection.Seeded (observe normal)
local infixl:70 " ▹ " => Term.app
variable {a : Alphabet}

/-- This larger alphabet is used only in the proof of soundness. -/
def semantic (a : Alphabet) : Alphabet :=
  { a with extra := fun x y => value x = value y }

theorem semantic_valid (h : a.OrbitValid) : (semantic a).OrbitValid :=
  ⟨h.toOrbitSplit,fun e => e⟩

def identify (h : a.OrbitValid) : Hom (tags a) (tags (semantic a)) :=
  Hom.ofEq fun _ _ e => LocalData.convert _ (.extra (congrArg (Finite.run (tags_valid h)) e))

variable (h : a.OrbitValid)

theorem run_identify (x : Program (tags a)) :
    Finite.run (tags_valid (semantic_valid h)) ((identify h).run x) =
      Finite.run (tags_valid h) x := by
  exact Quotient.inductionOn x fun _ => rfl

theorem identifies {x : Program (tags a)} {u : Term}
    (e : Finite.run (tags_valid h) x = value u) :
    (identify h).run x = code (tags (semantic a)) u := by
  revert e
  exact Quotient.inductionOn x fun _ d => LocalData.convert _ (.extra d)

include h in
theorem semantic_computes : Computes (tags (semantic a)) where
  s x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro f g u
    exact LocalData.convert (semantic a) (.extra
      (congrArg (Finite.run (tags_valid (valid h))) ((computes a).s
        (term (setup a) f) (term (setup a) g) (term (setup a) u))))
  k x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    exact LocalData.convert (semantic a) (.extra
      (congrArg (Finite.run (tags_valid (valid h))) ((computes a).k
        (term (setup a) f) (term (setup a) g))))

theorem datum_value (a : Alphabet) (i : ℕ) :
    value (datum a i) = Generation.run (value a.z) (value a.s) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [datum,DataTerms.value_app,ih]
    rfl

theorem count_of_accept {m : Program (tags a)} (u : Accept a m) :
    Count ((identify h).run m) := by
  obtain ⟨x,e,rfl⟩ := u
  let v := tags_valid h
  let y := Finite.run v x
  have d : Finite.Sat v (guardQ a) y := by
    apply (Finite.eq_at v (code (tags a) (observe a)) (code (tags a) Feedback.boxTerm) y).mpr
    have l := congrArg (Finite.run v) e
    exact (Finite.run_ap v (code (tags a) (observe a)) x).symm.trans
      (l.trans (Finite.run_ap v (code (tags a) Feedback.boxTerm) x))
  obtain ⟨i,k⟩ := (LocalData.domain_at h _).mp d
  have j := identifies h (k.symm.trans (datum_value a i).symm)
  change Count ((identify h).run (Finite.ap (code (tags a) (reader a)) x))
  rw [(identify h).ap,(identify h).code,j]
  have w : code (tags (semantic a)) (reader a ▹ datum a i) = numeral (tags (semantic a)) i :=
    LocalData.convert _ (.extra (congrArg (Finite.run (tags_valid (valid h))) (reads a i)))
  change Count (code (tags (semantic a)) (reader a ▹ datum a i))
  rw [w]
  exact count _ _

/-- Every derived program is also derived in the semantic quotient. -/
theorem image {x : Program (tags a)} (d : Proof a (Accept a) x) :
    Seeded.Fused.Proof (semantic a) ((identify h).run x) := by
  apply (proof_iff (semantic_computes h) (tags_valid (semantic_valid h))).mp
  exact transport (identify h) rfl rfl (count_of_accept h) d

theorem sound {p q : Sequent.Cell (Program (tags a))}
    (d : Proof a (Accept a) (key p q)) : Finite.Implies (tags_valid h) p q := by
  have e := image h d
  rw [(identify h).pairKey] at e
  have u := e.embed.sound (semantic_valid h)
  change Finite.Implies (tags_valid (semantic_valid h))
    ((identify h).cell p) ((identify h).cell q) at u
  simpa only [Finite.Implies,Finite.Sat,Hom.cell,run_identify] using u

end Hstar.Observation.Completion.Reflection.RankFold
