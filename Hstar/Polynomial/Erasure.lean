module

public import Hstar.Polynomial.Closure
public import Hstar.ScopedExpr
import Hstar.ExactArityClashes
import Hstar.GenericHeadTests
public import Hstar.Polynomial.Rounding
import Hstar.Semi
import Mathlib.Data.List.OfFn

/-!
# Exact erasure and rejection for every finite Church polynomial signature

A signature has m constructors; arity i counts the payload fields of
constructor i. Erasure supplies every handler with the same constant answer.
Erasure commutes exactly with the raw cast through SEMI. It reflects both
top and bottom on arbitrary inputs, giving rejection and output trichotomy.
Here SEMI is the verified closure with fixed points bottom, identity, and
top. No signature-specific rejection hypothesis is needed.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

/-- Finite syntax for λf z. f (K^(arity (m-1)) z) ... (K^(arity 0) z).
K is the constant-function combinator; exponent means repeated wrapping. -/
def eraseTerm {m : Nat} (arity : Fin m → Nat) : Term :=
  let args := (List.ofFn (fun i =>
    (.app (.const (constantTerm (arity i))) (.var 0) : Expr (Fin 2)))).reverse
  Expr.closeFin (args.foldl Expr.app (.var 1)).bindFin.bindFin

def erase {m : Nat} (arity : Fin m → Nat) (f : Behavior) : Behavior :=
  app (Algebra.denote (eraseTerm arity)) f

theorem erase_apply {m : Nat} (arity : Fin m → Nat) (f z : Behavior) :
    app (erase arity f) z = applyList f (List.ofFn (fun i => constant (arity i) z)).reverse := by
  simp only [erase, eraseTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Expr.eval_foldl_app, List.map_reverse, List.map_ofFn, Function.comp_def]
  change applyList f (List.ofFn (fun i =>
    app (Algebra.denote (constantTerm (arity i))) z)).reverse = _
  simp only [constantTerm_apply]

theorem post_constant (n : Nat) (s z : Behavior) :
    app (post n s) (constant n z) = constant n (app s z) := by
  apply eq_of_applyList_fin n
  intro env
  rw [post_apply n s _ _ (by simp)]
  change app s (applyList ((app raise)^[n] z) _) =
    applyList ((app raise)^[n] (app s z)) _
  rw [raise_iterate_applyList n z _ (by simp),
    raise_iterate_applyList n (app s z) _ (by simp)]

theorem constant_bot (n : Nat) : constant n (⊥ : Behavior) = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [constant, Function.iterate_succ_apply']
    change app raise (constant n ⊥) = ⊥
    rw [ih]
    exact k_bot

theorem erase_transport {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (r s f : Behavior) : erase arity (app (cast.transport r s) f) =
      Algebra.comp r (Algebra.comp (erase arity f) s) := by
  apply ext
  intro z
  rw [erase_apply, cast.transport_apply, Observation.Behavior.comp_apply,
    Observation.Behavior.comp_apply, erase_apply]
  have hh : handlers arity s (fun i => constant (arity i) z) =
      fun i => constant (arity i) (app s z) := by
    funext i
    exact post_constant (arity i) s z
  rw [hh]

private theorem eq_top_of_applyList_bot (n : Nat) (f : Behavior)
    (h : applyList f (List.replicate n ⊥) = ⊤) : f = ⊤ := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, applyList] at h
    exact eq_top_of_app_bot (ih (app f ⊥) h)

theorem erase_reflect_top {m : Nat} (arity : Fin m → Nat) (f : Behavior)
    (h : erase arity f = ⊤) : f = ⊤ := by
  have hh := congrArg (fun g => app g ⊥) h
  rw [erase_apply, top_apply] at hh
  simp only [constant_bot, List.ofFn_const, List.reverse_replicate] at hh
  exact eq_top_of_applyList_bot m f hh

/-- Erasure reflects bottom even before casting: at TOP every constant
handler is TOP, and applying any finite number of TOPs reflects bottom. -/
theorem erase_reflect_bot {m : Nat} (arity : Fin m → Nat) (f : Behavior)
    (h : erase arity f = ⊥) : f = ⊥ := by
  have hh := congrArg (fun g => app g ⊤) h
  rw [erase_apply, bot_apply] at hh
  simp only [constant_top, List.ofFn_const, List.reverse_replicate] at hh
  exact (applyList_top_eq_bot_iff m f).mp hh

theorem valid_iff_erase_le_identity {m : Nat} (arity : Fin m → Nat) (f : Behavior) :
    Valid arity f ↔ erase arity f ≤ Algebra.denote .identity := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (erase arity f) z ≤ app (Algebra.denote .identity) z
    rw [erase_apply, Observation.Behavior.identity_apply]
    exact h z
  · intro h z
    have hh := app_mono h (le_refl z)
    rwa [erase_apply, Observation.Behavior.identity_apply] at hh

/-- Every generated SEMI conjugation is the erasure of a cast instance. -/
theorem Cast.semi_erase_le_erase_raw {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : app semiCandidate (erase arity f) ≤ erase arity (app cast.raw f) := by
  rw [← semiStep_eq_semiCandidate]
  apply (semiStep_le_iff _ _).mpr
  intro p hp
  rw [← erase_transport cast]
  exact app_mono le_rfl (cast.transport_le hp.admissible f)

/-- Erasing a cast output equals SEMI applied to the erased input. -/
theorem Cast.erase_raw {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : erase arity (app cast.raw f) = app semiCandidate (erase arity f) := by
  apply le_antisymm ?_ (cast.semi_erase_le_erase_raw f)
  apply Algebra.le_of_app_le
  intro z
  change app (erase arity (app cast.raw f)) z ≤ app (app semiCandidate (erase arity f)) z
  rw [erase_apply]
  apply (cast.head_le_iff f _ _).mpr
  intro r s hadm
  rw [← erase_apply, erase_transport cast]
  have h := admissible_conjugation_le_semiStep hadm (erase arity f)
  rw [semiStep_eq_semiCandidate] at h
  exact app_mono h le_rfl

/-- Every output is an error, bottom, or a value whose erased answer is I. -/
theorem Cast.erase_trichotomy {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : app cast.raw f = ⊤ ∨ app cast.raw f = ⊥ ∨
      erase arity (app cast.raw f) = Algebra.denote .identity := by
  rcases semiCandidate_range (erase arity f) with h | h | h
  · exact Or.inr (Or.inl (erase_reflect_bot arity _ ((cast.erase_raw f).trans h)))
  · exact Or.inr (Or.inr ((cast.erase_raw f).trans h))
  · exact Or.inl (erase_reflect_top arity _ ((cast.erase_raw f).trans h))

/-- Valid sources cannot be raised to TOP: naturality at the bottom
section separates every natural output from TOP. -/
theorem Cast.not_top_of_valid {m : Nat} {a : Fin m → Nat} (c : Cast a)
    {f : Behavior} (hf : Valid a f) : app c.raw f ≠ Top.top := by
  intro ht
  have h := raw_natural c f hf ⊥ (fun _ => ⊥)
  rw [ht, applyList_top, bot_apply] at h
  exact _root_.top_ne_bot (h.antisymm _root_.bot_le)

/-- All invalid sources are raised to top, uniformly in the signature. -/
theorem Cast.rejects_invalid {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) (hf : ¬ Valid arity f) : app cast.raw f = ⊤ := by
  have hn : ¬ erase arity f ≤ Algebra.denote .identity :=
    fun h => hf ((valid_iff_erase_le_identity arity f).mpr h)
  have h := cast.semi_erase_le_erase_raw f
  rw [semiCandidate_raise hn] at h
  exact erase_reflect_top arity _ (_root_.le_top.antisymm h)

/-- The erasure error obligation is already below the raw cast, including
on invalid inputs and for the empty signature. -/
theorem Cast.erasure_obligation_le {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : app (app semiCandidate (erase arity f)) ⊥ ≤ app cast.raw f := by
  by_cases hf : Valid arity f
  · have h := app_mono (le_refl semiCandidate) ((valid_iff_erase_le_identity arity f).mp hf)
    rw [semiCandidate_identity] at h
    have hb := app_mono h (le_refl (⊥ : Behavior))
    rw [Observation.Behavior.identity_apply] at hb
    exact hb.trans _root_.bot_le
  · rw [cast.rejects_invalid f hf]
    exact _root_.le_top

theorem Cast.sup_erasure_obligation {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : app cast.raw f =
      app cast.raw f ⊔ app (app semiCandidate (erase arity f)) ⊥ :=
  (sup_eq_left.mpr (cast.erasure_obligation_le f)).symm

/-- Explicit finite syntax for repair of a closed finite normal tree. -/
def repairTerm {m : Nat} (arity : Fin m → Nat) (b : Bohm 0) : Term :=
  repairBody arity 0 (b.etaBody m)

theorem Cast.repairTerm_of_valid {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (b : Bohm 0) (hb : Valid arity (b.denote Fin.elim0)) :
    app cast.raw (b.denote Fin.elim0) = Algebra.denote (repairTerm arity b) := by
  let body := b.etaBody m
  have hv : AnswerBound (k := 0) arity body := by
    intro z args
    change (b.etaBody m).denote _ ≤ _
    rw [Bohm.denote_etaBody]
    exact hb z
  obtain ⟨v⟩ := round_of_answerBound cast body.weight (k := 0) body le_rfl hv
  have he : body.bindAll.denote Fin.elim0 = b.denote Fin.elim0 := Bohm.denote_etaNary b m
  have hu : app cast.raw (b.denote Fin.elim0) ≤ v.value := by
    apply (cast.le_iff _ _).mpr
    intro r s hadm
    apply le_of_applyList_fin m
    intro env
    rw [cast.transport_apply]
    have h := v.upper s env Fin.elim0
    change (b.etaBody m).denote _ ≤ _ at h
    rw [Bohm.denote_etaBody] at h
    exact (app_mono le_rfl h).trans ((Algebra.admissible_iff r s).mp hadm _)
  exact (hu.antisymm (he ▸ v.lower)).trans v.syntax_eq

/-- A uniform repaired-candidate equation for every finite normal tree,
including all invalid inputs. The repair contains no A application. -/
theorem Cast.repairTerm_spec {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (b : Bohm 0) : app cast.raw (b.denote Fin.elim0) =
      Algebra.denote (repairTerm arity b) ⊔
        app (app semiCandidate (erase arity (b.denote Fin.elim0))) ⊥ := by
  by_cases hb : Valid arity (b.denote Fin.elim0)
  · rw [← cast.repairTerm_of_valid b hb]
    exact cast.sup_erasure_obligation _
  · rw [cast.rejects_invalid _ hb]
    have hn : ¬ erase arity (b.denote Fin.elim0) ≤ Algebra.denote .identity :=
      fun h => hb ((valid_iff_erase_le_identity _ _).mpr h)
    rw [semiCandidate_raise hn, top_apply, sup_top_eq]

/-- Every cast implementing a finite Church polynomial signature is a closure. -/
theorem Cast.closure {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) :
    Observation.Behavior.closure cast.raw = cast.raw :=
  cast.closure_eq cast.rejects_invalid

theorem Cast.idempotent_all {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (f : Behavior) : app cast.raw (app cast.raw f) = app cast.raw f :=
  cast.idempotent cast.rejects_invalid f

theorem Cast.preservesJoin_all {m : Nat} {arity : Fin m → Nat} (cast : Cast arity) :
    PreservesJoin cast.raw := cast.preservesJoin cast.rejects_invalid

end Hstar.Polynomial
