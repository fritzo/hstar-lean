module

public import Hstar.Oracle.BoardExistence
public import Hstar.Oracle.BoardComplement
import Hstar.Oracle.AgreementTests

/-! # A one-level assertion of strict complement existence
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open DataTerms (value)
open Formal (first second pointwise push)
open Spelling (Raw)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

inductive Solvable : U → U → Prop where
  | step {x y} : Shortcut x y → Solvable x y
  | existsMask (f : Term) :
      Solvable (denial (send (Raw.cell a (Complement.request a.orbitTerm f)))).key
        (send (absurdQ U)).key

abbrev Named : U → U → Prop := Closure Solvable

theorem mask_sound (h : a.Valid) {x y : U} (b : Solvable x y) :
    View (Finite.Implies h) x y := by
  cases b with
  | step d => exact shortcut_sound h d
  | existsMask f =>
    rw [denial_eq]
    apply view (r := Finite.Implies h)
    intro e bad
    have he : Generation.Enumerates (Data (value a.z) (value a.s)) (value a.orbitTerm) := by
      rw [value_orbit]
      exact Generation.orbit_enumerates _ _
    obtain ⟨w,m⟩ := Complement.witness h he h.toSplits.selectable f e
    have no : Sat h (Raw.cell a (Agreement.reject (Complement.request a.orbitTerm f))) e := bad
    exact False.elim ((Agreement.reject_at h _ e).mp no w m)

theorem named_sound (h : a.Valid) {x y : U} (d : Named x y) : View (Finite.Implies h) x y :=
  Closure.read h (Finite.rules h) (fun b => mask_sound h b) d

theorem named_discard : Discard a (Named (a := a)) := by
  intro f p g d
  obtain ⟨p,rfl⟩ := Entry.read g
  unfold address at *
  rw [Spelling.Raw.key_eq,send_pull] at d
  rw [Spelling.Raw.key_eq,Spelling.Raw.unit_eq]
  let q := Raw.cell a (Complement.request a.orbitTerm f)
  let r := derives (Agree (send (guardCell a))) Solvable
  have c : Logic r := logic
  have b : r (reject q) (absurdQ U) := by
    change Named (send (reject q)).key _
    rw [← denial_eq]
    exact .given (.existsMask f)
  have m : r q (p.pull (B).tl) := d
  have u := c.pull m (repack U)
  rw [Cell.pull_pull p,repack,(B).tl_push] at u
  exact c.use_existence _ b p u

theorem named_contains {x y : U} (d : Plus x y) : Named x y :=
  d _ ⟨fun b => b.map fun h => .step h,fun b => b.bind fun h => h⟩ named_discard

open Power (Ctx Pred)
open Spelling

theorem named_full (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Named (address a (env (Raw.data a) Γ)) (address a (query a (Raw.data a) p)) :=
  named_contains (plus_full a d)

end Hstar.Observation.Completion.Reflection.Board
