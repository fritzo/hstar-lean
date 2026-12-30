module

public import Hstar.Oracle.OrbitSplit
public import Hstar.Oracle.StageDecoder
public import Hstar.Oracle.FiniteAlphabet

/-! # The guard equations hold for power set stages, with no global decoder
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation Shallow DataTerms

namespace Reflection.Finite

structure Alphabet.OrbitValid (a : Alphabet) : Prop
    extends OrbitSplit (value a.z) (value a.s) (value a.k) where
  sound : ∀ {x y}, a.extra x y → value x = value y

theorem Alphabet.Valid.orbitValid {a : Alphabet} (h : a.Valid) : a.OrbitValid :=
  ⟨⟨h.seed,by rw [h.next]⟩,h.sound⟩

end Reflection.Finite

namespace Insertion
open Reflection.Finite
variable {T : DataPrograms ℕ} {s : Completion}

theorem admits_decoder (h : ∀ n, app s (T.point n) = T.point (n + 1)) :
    OrbitSplit (T.point 0) s (decode T s) := by
  have eq (n : ℕ) : run (T.point 0) s n = T.point n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,ih,h]
  exact OrbitSplit.iff_points.mpr ⟨decode_zero h, fun n => by rw [eq,decode_succ h]⟩

variable {α : Type} (A : DataPrograms α) (i : α)

theorem power_split :
    OrbitSplit (start A i) (powerObject A) (decode (stages A i) (powerObject A)) := by
  rw [show start A i = (stages A i).point 0 from run_stage A i 0]
  exact admits_decoder (successor A i)

def emptyTerm (d : DataTerms) (z : Term) :=
  Term.app (d.trees.collapse equalTerm) (Term.app .inl z)

def powerAlphabet (d : DataTerms) (z : Term) : Alphabet where
  z := emptyTerm d z
  s := powerTerm d
  k := decodeTerm (stageTerms d z) (emptyTerm d z) (powerTerm d)
  style := .fixed

variable {A i} {d : DataTerms} {z : Term}

theorem value_empty (h : d.Spells A) (e : value z = A.point i) :
    value (emptyTerm d z) = start A i := by
  simp only [emptyTerm,value_app,e,value_present h]
  rfl

theorem power_admissible (h : d.Spells A) (e : value z = A.point i) :
    (powerAlphabet d z).OrbitValid := by
  refine ⟨?_,fun b => False.elim b⟩
  have k : value (emptyTerm d z) = (stages A i).point 0 :=
    (value_empty h e).trans (run_stage A i 0)
  have dec : value (decodeTerm (stageTerms d z) (emptyTerm d z) (powerTerm d)) =
      decode (stages A i) (powerObject A) :=
    value_decode (spells_stages A i h e) k (value_power h)
  simp only [powerAlphabet,dec,value_empty h e,value_power h]
  exact power_split A i

theorem strict_extension (h : d.Spells A) (e : value z = A.point i) :
    let a := powerAlphabet d z
    a.OrbitValid ∧ ∀ k, ¬ Splits (value a.z) (value a.s) k := by
  refine ⟨power_admissible h e,fun k => ?_⟩
  simp only [powerAlphabet,value_empty h e,value_power h]
  exact no_power_split A i k

end Insertion
end Hstar.Observation.Completion
