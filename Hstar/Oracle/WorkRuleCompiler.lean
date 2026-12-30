module

public import Hstar.Oracle.WorkOpenAtom
public import Hstar.Oracle.WorkNativeAdmission

/-! # Compiling a signed Horn law to one sufficient internal certificate
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Flat Sequent
open Delta (Program code)
open Formal (push)
local notation "B" => Sequent.basis Program
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k

structure Law where
  inputs : List Atom
  output : Atom

namespace Law
def family (c : Law) : Family := fun σ =>
  ⟨c.inputs.map (Atom.instanceAt σ),c.output.instanceAt σ⟩

def context : List Atom → Term
  | [] => Spell.top
  | a :: l => push a.body (context l)

/-- The certificate is a single ground claim in the existing proof predicate. -/
def certificate (c : Law) := seq (context c.inputs) c.output.body

def size : List Atom → ℕ
  | [] => 0
  | a :: l => max a.width (size l)

theorem push_comp {x y t u v : Term} (i : code (x ◆ t) = code u)
    (j : code (y ◆ t) = code v) : code (push x y ◆ t) = code (push u v) :=
  ((B).push_dot (code x) (code y) (code t)).trans (congrArg₂ (B).push i j)

theorem specialize_context (l : List Atom) (σ : ℕ → Term) {n : ℕ} (h : size l ≤ n) :
    code (context l ◆ (K ▹ pack n σ)) =
    code (reading.hypotheses (l.map (Atom.instanceAt σ))).term := by
  induction l with
  | nil =>
    let z := code (K ▹ Term.bottom)
    have a := specialize σ (n := n) (.const .bottom) (Nat.zero_le _)
    exact ((B).atom_dot z z (code (K ▹ pack n σ))).trans (congrArg₂ (B).atom a a)
  | cons a l k =>
    obtain ⟨u,v⟩ := max_le_iff.mp h
    exact push_comp (a.specialize_body σ u) (k v)

theorem fragment (c : Law) (σ : ℕ → Term) : Fragment (c.family σ) := by
  refine ⟨c.output.supported σ,?_⟩
  intro p h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact a.supported σ

variable {s : Bundle} {b : Bool}

theorem instantiate (c : Law) (h : core b ⊆ s) (e : Proves s c.certificate) (σ : ℕ → Term) :
    Proves s (reading.statement (c.family σ)) := by
  let n := max (size c.inputs) c.output.width
  have u := universal_pull h e (K ▹ pack n σ)
  have l := specialize_context c.inputs σ (n := n) (le_max_left ..)
  have r := c.output.specialize_body σ (n := n) (le_max_right ..)
  exact .yes u (equations h (push_comp l r))

theorem conservative (c : Law) (h : core b ⊆ s) (j : bridges ⊆ s)
    (e : Proves s c.certificate) : Conservative s [c.family] := by
  apply compile h j
  · intro a u
    obtain rfl := List.mem_singleton.mp u
    exact c.fragment
  intro a u
  obtain rfl := List.mem_singleton.mp u
  exact c.instantiate h e

end Law
end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
