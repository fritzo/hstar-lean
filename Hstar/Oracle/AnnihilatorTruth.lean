module

public import Hstar.Oracle.AnnihilatorPrinciple
public import Hstar.Oracle.FlatRelated
import Hstar.Oracle.LoopInvariant
import Hstar.Oracle.FlatTruth
import Hstar.Oracle.LocalAdequacy

/-! # Truth of unranked formulas with membership by ordinary application
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open Reflection.Finite (Alphabet)
open LocalData (Syntax term evaluate domain tags_valid)
open Power (Ctx Pred Env)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "B" => Sequent.basis (Syntax a)
local notation "G" => zeroSorts a
local notation "D" => domain a
local notation "L" => language D

theorem related_guard (s : Power.Base) : Related h ((G).guard s) (guardFor D s) := by
  cases s with
  | sets => exact Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).bot)
  | num =>
    intro e
    have t := Flat.related_guard h .j .num e
    have k : LocalData.Truth h D e ↔ LocalData.Truth h ((Loop.stream a).guard a) e :=
      (LocalData.domain_at h e).trans (Loop.guard_at h e).symm
    change Decodes _ (LocalData.Truth h D e)
    rw [propext k]
    exact t

theorem related_env : (Γ : Ctx) → Related h ((G).env Γ) (context D Γ)
  | [] => Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).bot)
  | s :: Γ => ((related_guard h s).pull (B).hd).meet ((related_env Γ).pull (B).tl)

theorem related_formula {Γ : Ctx} : (p : Pred Γ) →
    Related h ((G).lang.translate p) ((L).translate p)
  | .eq x y => by
    rw [Language.translate,Language.translate]
    exact Related.eq h (transNum B x) (transNum B y)
  | .mem x (.var i) => by
    rw [Language.translate,Language.translate]
    exact Related.eq h ((B).sub (proj B i) (transNum B x)) ((B).ap (B).k (B).bot)
  | .mem x (.name p) => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).pull ((B).plug (transNum B x))
  | .bot => by
    rw [Language.translate,Language.translate]
    exact Related.eq h ((B).ap (B).k (B).bot) ((B).ap (B).k (B).top)
  | .meet p q => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).meet (related_formula q)
  | .imp p q => by
    rw [Language.translate,Language.translate]
    exact (related_formula p).imp (related_formula q)
  | .all s p => by
    rw [Language.translate,Language.translate]
    exact (related_guard h s).bind (related_formula p)

theorem env_eq (a : Alphabet) (Γ : Ctx) :
    (zeroSorts a).env Γ = (sorts a .j).env Γ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => simp only [Sorts.env,ih]; rfl

variable {Γ : Ctx}

theorem sound (p : Pred Γ) (ρ : Env Γ)
    (u : LocalData.Entails h (context D Γ) ((L).translate p)) :
    Power.eval ρ p := by
  induction Γ with
  | nil =>
    let e := DataTerms.value .bottom
    exact (LocalData.closed_iff h p e ρ).mp (u e (Finite.unit_at (tags_valid h) e))
  | cons s Γ ih =>
    let τ : Env Γ := fun i => ρ (.there i)
    have e : @Power.push _ _ τ (ρ .here) = @ρ := by
      funext t i
      cases i <;> rfl
    rw [← e]
    have l : Logic (LocalData.Entails h) := LocalData.rebase_logic (Finite.model (tags_valid h))
      (term a a.z) (term a a.s) (term a a.fold)
    have g := l.generalizeBound (p := context D Γ) (g := guardFor D s)
        (q := (L).translate p) u
    exact ih (.all s p) τ (by rw [Language.translate]; exact g) (ρ .here)

open DataTerms (value)
theorem source_iff (p : Power.Source.Formula Γ) :
    Seq (evaluate h (erase ((G).env Γ))) (evaluate h (erase ((G).lang.translate p.encode))) ↔
      ∀ ρ : Env Γ, p.trueAt ρ := by
  refine ⟨fun u ρ => (p.meaning ρ).mp (sound h p.encode ρ
    (((related_env h Γ).seq_iff (related_formula h p.encode)).mp u)),fun t =>
    ⟨(related_env h Γ).form,(related_formula h p.encode).form,?_⟩⟩
  intro e d
  rw [env_eq] at d
  obtain ⟨ρ,i⟩ := assignment h .j d
  let b := Enumerated.language (value a.z) (value a.s) (Splits.fold (value a.k))
  let τ : Env Γ := fun {s} => match s with
    | .num => fun x => ρ x
    | .sets => fun x n => app (app (proj b x) e) (Generation.run (value a.z) (value a.s) n) =
      embed (⊥ : Behavior)
  have m : Splits.Matches (value a.z) (value a.s) (value a.k) e τ := ⟨i.numbers,fun _ _ => Iff.rfl⟩
  exact ((related_formula h p.encode).holds e).mpr
    ((LocalData.exact_output h p.encode m).mpr ((p.meaning τ).mpr (t τ)))
end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
