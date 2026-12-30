module

public import Hstar.Oracle.FiniteAlphabet
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # An equation recognizes any enumerated data with a uniform diagonal
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

/-- A program comparing two data. We require no behavior off the domain. -/
def Diagonal (D : Completion → Prop) (u : Completion) :=
  ∀ x, D x → app (app u x) x = I ∧ ∀ y, D y → y ≠ x → app (app u x) y = BOT

variable {D : Completion → Prop} {e u : Completion}

theorem Diagonal.selectable (h : Diagonal D u) : Selectable D :=
  fun x hx => ⟨app u x,h x hx⟩

theorem recognize (he : Enumerates D e) (h : Diagonal D u) (x : Completion) :
    select e (app u x) = app box x ↔ D x := by
  refine ⟨fun eq => (select_box_iff he h.selectable x).mp ⟨_,eq⟩,fun hx => ?_⟩
  obtain ⟨yes,no⟩ := h x hx
  apply ext_app
  intro f
  rw [select_at he,box_at]
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup_of_le ⟨x,hx⟩ ?_)
  · by_cases eq : y.val = x
    · rw [eq,yes,identity_apply]
    rw [no _ y.property eq,bot_apply]
    exact embed_bot_le _
  change app f x ≤ app (app (app u x) x) (app f x)
  rw [yes,identity_apply]

noncomputable def compareData (k : Completion) :=
  app (concrete.foldWith (Splits.fold k) (app K (Splits.probe k 0))
    (comp K (Small.previous k))) BOT

variable {z s k : Completion}

theorem compare_at (h : Splits z s k) (n : ℕ) :
    app (compareData k) (run z s n) = Splits.probe k n := by
  unfold compareData
  induction n with
  | zero => rw [run,h.isFold.seed,k_apply]
  | succ n ih =>
    rw [run,h.isFold.next,ih,comp_apply,k_apply]
    apply ext_app
    intro x
    rw [Small.previous_at]
    rfl

theorem compare_diagonal (h : Splits z s k) :
    Diagonal (Data z s) (compareData k) := by
  rintro _ ⟨n,rfl⟩
  rw [compare_at h]
  refine ⟨by rw [h.probe_run,ite_eq_left rfl],?_⟩
  rintro _ ⟨m,rfl⟩ off
  rw [h.probe_run,ite_eq_right (show n ≠ m from fun e => off (e ▸ rfl))]

theorem orbit_recognize (h : Splits z s k) (x : Completion) :
    select (orbit z s) (app (compareData k) x) = app box x ↔ Data z s x :=
  recognize (orbit_enumerates z s) (compare_diagonal h) x

def Alphabet.compareTerm (a : Alphabet) :=
  a.fold ▹ (Term.k ▹ (DataTerms.cases .identity .bottom ◆ a.k)) ▹
    (Term.k ◆ a.prev) ▹ Term.bottom

theorem value_compare (a : Alphabet) : value a.compareTerm = compareData (value a.k) := by
  simp only [Alphabet.compareTerm,value_app,value_comp,value_bot,value_fold,value_prev,
    DataTerms.cases]
  rfl

end Hstar.Observation.Completion.Reflection.Finite
