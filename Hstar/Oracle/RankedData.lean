module

public import Hstar.Oracle.RankedLanguage
import Hstar.Oracle.CompletedOrder

/-! # Generated data slots and fold certificates

An arbitrary slot holds any completed behavior, including divergence.
A generated slot must lie on the orbit of the seed. No assumption on
the tail after the last slot is required.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete hd_pair tl_pair bin_at)
open Power (Base Ctx)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

def Data (z s x : Completion) := ∃ n, run z s n = x

def Slot (z s : Completion) : Base → Completion → Prop
  | .num, x => Data z s x
  | .sets, _ => True

def Fits (z s : Completion) : Ctx → Completion → Prop
  | [], _ => True
  | t :: Γ, e => Slot z s t (app concrete.hd e) ∧ Fits z s Γ (app concrete.tl e)

variable {z s k e x y : Completion} {Γ : Ctx} {t : Base}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "R" => ranked z s k

theorem Fits.push (he : Fits z s Γ e) (hx : Slot z s t x) :
    Fits z s (t :: Γ) (pair x e) := by
  rw [Fits, hd_pair, tl_pair]
  exact ⟨hx,he⟩

theorem Data.next (hx : Data z s x) : Data z s (app s x) := by
  obtain ⟨n,rfl⟩ := hx
  exact ⟨n+1,rfl⟩

private theorem fold_closed (h : Splits z s k) {f a : Completion}
    (ha : ∀ x y, Data z s x → Data z s y → Data z s (app (app a x) y))
    (hx : Data z s x) (hy : Data z s y) (hf : Data z s (app f x)) :
    Data z s (app (app (concrete.foldWith (Splits.fold k) f a) x) y) := by
  obtain ⟨n,rfl⟩ := hy
  induction n with
  | zero => rw [run, h.isFold.seed]; exact hf
  | succ n ih => rw [run, h.isFold.next]; exact ha _ _ ih hx

theorem Binary.closed (h : Splits z s k) {a : Completion} (d : Binary L (Splits.fold k) a) :
    ∀ x y, Data z s x → Data z s y → Data z s (app (app a x) y) := by
  induction d with
  | ignore =>
    intro a b ha _
    change Data z s (app (app (comp K s) a) b)
    rw [comp_apply, k_apply]
    exact ha.next
  | iterate _ ih =>
    intro a b ha hb
    exact fold_closed (f := I) h ih ha hb (by rw [identity_apply]; exact ha)
  | start _ ih =>
    intro a b ha hb
    exact fold_closed (f := app K z) h ih ha hb (by rw [k_apply]; exact ⟨0,rfl⟩)

theorem Datum.value (h : Splits z s k) {a : Completion} (d : Datum L (Splits.fold k) Γ a)
    (he : Fits z s Γ e) : Data z s (app a e) := by
  induction d generalizing e with
  | here => exact he.1
  | @skip Γ t x _ ih =>
    change Data z s (app (comp x concrete.tl) e)
    rw [comp_apply]
    exact ih he.2
  | seed =>
    change Data z s (app (app K z) e)
    rw [k_apply]
    exact ⟨0,rfl⟩
  | next _ ih =>
    rw [Basis.succT, show (L).dot = comp from rfl, comp_apply]
    exact (ih he).next
  | @binary Γ a u v hb _ _ ihu ihv =>
    change Data z s (app (concrete.bin a u v) e)
    rw [bin_at]
    exact hb.closed h _ _ (ihu he) (ihv he)

theorem Arg.value (h : Splits z s k) {a : Completion} (d : Arg L (Splits.fold k) Γ t a)
    (he : Fits z s Γ e) : Slot z s t (app a e) := by
  cases t with
  | num => exact Datum.value h d he
  | sets => trivial

theorem bind_at (h : Splits z s k) (t : Base) (q : Query) (e : Completion) :
    ((R).bind t q).Accepts e ↔ ∀ x, Slot z s t x → q.Accepts (pair x e) := by
  cases t with
  | num => exact q.over_at (orbit_enumerates z s) h.selectable e
  | sets =>
    change q.all.Accepts e ↔ _
    simp only [Query.all_at, Slot, true_implies]

end Hstar.Observation.Completion.Reflection
