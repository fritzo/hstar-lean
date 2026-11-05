module

public import Hstar.PolynomialCasts
public import Hstar.SemiJoin
import Hstar.MaskDensity
import Hstar.PolynomialRounding

/-! Raw A casts for polynomial signatures are closures without an outer V. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

namespace Polynomial

def Valid {m : Nat} (arity : Fin m → Nat) (f : Behavior) : Prop :=
  ∀ z, applyList f (List.ofFn (fun i => constant (arity i) z)).reverse ≤ z

/-- A finite valid source has a natural constructor join between every
admissible transport of the source and its one-step raw cast. -/
theorem round_closed_constructed {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) (b : Bohm 0)
    (h : Valid arity (b.denote Fin.elim0)) :
    ∃ v : Behavior, ConstructorJoin arity v ∧ Natural arity v ∧
      v ≤ app cast.raw (b.denote Fin.elim0) ∧
      ∀ r s, Algebra.Admissible r s → app (cast.transport r s) (b.denote Fin.elim0) ≤ v := by
  let body := b.etaBody m
  have hb : AnswerBound (k := 0) arity body := by
    intro z args
    change (b.etaBody m).denote _ ≤ _
    rw [Bohm.denote_etaBody]
    change applyList (b.denote Fin.elim0) (List.ofFn (fun i => constant (arity i) z)).reverse ≤ z
    exact h z
  obtain ⟨v⟩ := round_of_answerBound cast body.weight (k := 0) body le_rfl hb
  have he : body.bindAll.denote Fin.elim0 = b.denote Fin.elim0 := Bohm.denote_etaNary b m
  refine ⟨v.value, v.constructors, v.natural, he ▸ v.lower, ?_⟩
  intro r s hadm
  apply le_of_applyList_fin m
  intro env
  rw [cast.transport_apply]
  have hu := v.upper s env Fin.elim0
  change (b.etaBody m).denote _ ≤ _ at hu
  rw [Bohm.denote_etaBody] at hu
  change applyList (b.denote Fin.elim0) (List.ofFn (handlers arity s env)).reverse ≤
    app s (applyList v.value (List.ofFn env).reverse) at hu
  exact (app_mono le_rfl hu).trans ((Algebra.admissible_iff r s).mp hadm _)

/-- Compatibility interface retaining the original naturality contract. -/
theorem round_closed {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) (b : Bohm 0)
    (h : Valid arity (b.denote Fin.elim0)) :
    ∃ v : Behavior, Natural arity v ∧ v ≤ app cast.raw (b.denote Fin.elim0) ∧
      ∀ r s, Algebra.Admissible r s → app (cast.transport r s) (b.denote Fin.elim0) ≤ v := by
  obtain ⟨v, _, hn, hl, hu⟩ := round_closed_constructed cast b h
  exact ⟨v, hn, hl, hu⟩

private theorem exists_code (f : Behavior) : ∃ c : Observation.Code, ofCode c = f := by
  induction f using Quotient.inductionOn with | h c => exact ⟨c, rfl⟩

private theorem exists_codes (xs : List Behavior) : ∃ cs : List Observation.Code, cs.map ofCode = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨cs, rfl⟩ := ih
    obtain ⟨c, hc⟩ := exists_code x
    exact ⟨c :: cs, by simp only [List.map_cons, hc]⟩

/-- To bound a valid raw output it suffices to bound the finite constructor
joins below it. This does not assert that the output itself is a finite join. -/
theorem Cast.le_of_constructor_joins {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    {f z : Behavior} (hf : Valid arity f)
    (h : ∀ v, ConstructorJoin arity v → v ≤ app cast.raw f → v ≤ z) :
    app cast.raw f ≤ z := by
  apply (cast.le_iff f z).mpr
  intro r s hadm
  obtain ⟨t, ht⟩ := exists_code (cast.transport r s)
  let c : Observation.Context := .appRight t .hole
  have hc (x : Behavior) : c.act x = app (cast.transport r s) x := by
    change app (ofCode t) x = _
    rw [ht]
  rw [← hc f]
  apply c.act_le_of_bohm
  intro b hb
  obtain ⟨v, hv, _, hl, hu⟩ := round_closed_constructed cast b
    (fun z => (applyList_mono hb _).trans (hf z))
  rw [hc]
  exact (hu r s hadm).trans (h v hv (hl.trans (app_mono le_rfl hb)))

/-- Finite Böhm approximation is applied to the original source in its whole
observation context. No arbitrary retraction is distributed over a join. -/
theorem raw_natural {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) (hf : Valid arity f) : Natural arity (app cast.raw f) := by
  intro s env
  apply (cast.head_le_iff f (List.ofFn (handlers arity s env)).reverse _).mpr
  intro r sec hadm
  obtain ⟨t, ht⟩ := exists_code (cast.transport r sec)
  obtain ⟨cs, hcs⟩ := exists_codes (List.ofFn (handlers arity s env)).reverse
  let c : Observation.Context := cs.foldl Observation.Context.appLeft (.appRight t .hole)
  have hc (x : Behavior) : c.act x =
      applyList (app (cast.transport r sec) x) (List.ofFn (handlers arity s env)).reverse := by
    rw [Observation.Context.fold_appLeft_act]
    change applyList (app (ofCode t) x) (cs.map ofCode) = _
    rw [ht, hcs]
  rw [← hc f]
  apply c.act_le_of_bohm
  intro b hb
  have hv : Valid arity (b.denote Fin.elim0) := fun z => (applyList_mono hb _).trans (hf z)
  obtain ⟨v, hn, hl, hu⟩ := round_closed cast b hv
  rw [hc]
  exact ((applyList_mono (hu r sec hadm) _).trans (hn s env)).trans
    (app_mono le_rfl (applyList_mono (hl.trans (app_mono le_rfl hb)) _))

namespace Cast

variable {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)

theorem top : app cast.raw ⊤ = ⊤ := _root_.le_top.antisymm (cast.extensive ⊤)

theorem idempotent (raise : ∀ f : Behavior, ¬ Valid arity f → app cast.raw f = ⊤)
    (f : Behavior) : app cast.raw (app cast.raw f) = app cast.raw f := by
  by_cases hf : Valid arity f
  · exact cast.fixed_of_natural (raw_natural cast f hf)
  · rw [raise f hf, cast.top]

theorem closure_eq (raise : ∀ f : Behavior, ¬ Valid arity f → app cast.raw f = ⊤) :
    closure cast.raw = cast.raw := by
  apply ext
  intro f
  apply le_antisymm
  · exact closure_le cast.raw (cast.extensive f) (cast.idempotent raise f).le
  · exact (app_mono le_rfl (le_closure cast.raw f)).trans (map_closure_le cast.raw f)

theorem preservesJoin (raise : ∀ f : Behavior, ¬ Valid arity f → app cast.raw f = ⊤) :
    PreservesJoin cast.raw := by
  intro f g
  have hfixed : app cast.raw (app cast.raw f ⊔ app cast.raw g) = app cast.raw f ⊔ app cast.raw g := by
    by_cases hf : Valid arity f
    · by_cases hg : Valid arity g
      · exact cast.fixed_of_natural ((raw_natural cast f hf).sup (raw_natural cast g hg))
      · rw [raise g hg, sup_top_eq, cast.top]
    · rw [raise f hf, top_sup_eq, cast.top]
  apply le_antisymm
  · exact (app_mono le_rfl (sup_le_sup (cast.extensive f) (cast.extensive g))).trans_eq hfixed
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem is_closure (raise : ∀ f : Behavior, ¬ Valid arity f → app cast.raw f = ⊤) :
    (Algebra.denote .identity : Behavior) ≤ cast.raw ∧ Algebra.comp cast.raw cast.raw = cast.raw := by
  constructor
  · apply Algebra.le_of_app_le
    intro f
    exact (Algebra.identity_apply f).le.trans (cast.extensive f)
  · apply ext
    intro f
    rw [Observation.Behavior.comp_apply, cast.idempotent raise]

end Cast
end Polynomial
end Hstar
