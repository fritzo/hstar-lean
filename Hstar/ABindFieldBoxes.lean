module

public import Hstar.ZeroCompositeDensity
public import Hstar.AApplications
import Hstar.AReduction
import Hstar.ArgumentMasks
import Hstar.BohmStrictness
import Hstar.GenericHeadTests
import Hstar.NormalReadback
import Hstar.StrictPairCompleteness
import Mathlib.Data.List.OfFn

/-! Field-storing sections and exact retractions with several independent tests. -/

public section

namespace Hstar.ABindFieldBoxes

open Observation (Behavior)
open Observation.Behavior

private def sectionBody (n : Nat) : Expr (Fin (n + 2)) :=
  ((List.ofFn (fun i : Fin n => Expr.var i.castSucc.succ)).reverse).foldl Expr.app
    (.app (.var 0) (.var (Fin.last (n + 1))))

/-- `λx a₁ … aₙ k. k x a₁ … aₙ`. All fields remain available to the selector. -/
def pack (n : Nat) : Behavior := Algebra.denote (sectionBody n).abstractAll

theorem section_apply (n : Nat) (x k : Behavior) (fields : Fin n → Behavior) :
    applyList (app (pack n) x) ((List.ofFn fields).reverse ++ [k]) =
      applyList (app k x) (List.ofFn fields).reverse := by
  let env : Fin (n + 2) → Behavior := Fin.cases k (Fin.snoc fields x)
  have h := Expr.abstractAll_apply (sectionBody n) env
  rw [List.ofFn_succ, List.reverse_cons] at h
  change applyList (pack n) ((List.ofFn (Fin.snoc fields x)).reverse ++ [k]) = _ at h
  rw [reverse_ofFn_snoc, List.cons_append, applyList] at h
  rw [h, sectionBody, Expr.eval_foldl_app, List.map_reverse, List.map_ofFn]
  simp only [env, Algebra.eval, Fin.cases_zero, Function.comp_def, Fin.cases_succ, Fin.snoc_castSucc]
  have he : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
  rw [he, Fin.cases_succ, Fin.snoc_last]
  rfl

def payloadSelector (n : Nat) : Behavior :=
  Algebra.denote (Expr.var (Fin.last n) : Expr (Fin (n + 1))).abstractAll

theorem payloadSelector_apply (n : Nat) (x : Behavior) (fields : Fin n → Behavior) :
    applyList (app (payloadSelector n) x) (List.ofFn fields).reverse = x := by
  have h := Expr.abstractAll_apply (.var (Fin.last n)) (Fin.snoc fields x)
  rw [reverse_ofFn_snoc, applyList] at h
  simpa only [payloadSelector, Algebra.eval, Fin.snoc_last] using h

/-- The basic retraction reads the payload after putting TOP in all fields. -/
def decode (n : Nat) : Behavior :=
  stackMap ((List.ofFn (fun _ : Fin n => (⊤ : Behavior))).reverse ++ [payloadSelector n])

theorem decode_section (n : Nat) (x : Behavior) : app (decode n) (app (pack n) x) = x := by
  rw [decode, stackMap_apply, section_apply, payloadSelector_apply]

theorem decode_apply (n : Nat) (x : Behavior) :
    app (decode n) x = applyList x (List.replicate n ⊤ ++ [payloadSelector n]) := by
  rw [decode, stackMap_apply]
  simp only [List.ofFn_const, List.reverse_replicate]

/-- Each test is a concrete SKJ function that kills every unmodified section value. -/
@[expose] def SafeTest (n : Nat) (test : Behavior) : Prop :=
  ∀ x, app test (app (pack n) x) = ⊥

/-- A shared retraction with any finite number of safe tests. -/
@[expose] def retraction (n : Nat) (tests : List Behavior) : Behavior :=
  tests.foldr (· ⊔ ·) (decode n)

theorem retraction_preservesJoin (n : Nat) (tests : List Behavior)
    (h : ∀ t ∈ tests, PreservesJoin t) : PreservesJoin (retraction n tests) := by
  induction tests with
  | nil => exact stackMap_preservesJoin _
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have htail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    intro x y
    change app (t ⊔ retraction n ts) (x ⊔ y) = app (t ⊔ retraction n ts) x ⊔ app (t ⊔ retraction n ts) y
    simp only [sup_app, ht x y, htail x y]
    ac_rfl

theorem decode_le_retraction (n : Nat) (tests : List Behavior) :
    decode n ≤ retraction n tests := by
  induction tests with
  | nil => exact le_rfl
  | cons t ts ih => exact ih.trans le_sup_right

theorem test_le_retraction {n : Nat} {tests : List Behavior} {t : Behavior}
    (h : t ∈ tests) : t ≤ retraction n tests := by
  induction tests with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

/-- Every test may be exercised in the same observation, while cancellation
remains exact on all section inputs. -/
theorem retraction_exact (n : Nat) (tests : List Behavior)
    (hsafe : ∀ test ∈ tests, SafeTest n test) :
    Algebra.comp (retraction n tests) (pack n) = (Algebra.denote .identity : Behavior) := by
  apply Observation.Behavior.ext
  intro x
  rw [Observation.Behavior.comp_apply, Observation.Behavior.identity_apply]
  induction tests with
  | nil => exact decode_section n x
  | cons test tests ih =>
    change app (test ⊔ retraction n tests) (app (pack n) x) = x
    rw [sup_app, hsafe test (by simp) x, ih (fun t ht => hsafe t (by simp [ht])), bot_sup_eq]

/-- Put BOT in the selector slot. This whole test kills every section image,
regardless of the fields, payload, and any trailing arguments. -/
theorem safe_arity_test (n : Nat) (fields : Fin n → Behavior) (tail : List Behavior) :
    SafeTest n (Algebra.comp div (stackMap ((List.ofFn fields).reverse ++ ⊥ :: tail))) := by
  intro x
  rw [Observation.Behavior.comp_apply, stackMap_apply, ← List.singleton_append, ← List.append_assoc,
    applyList_append, section_apply, bot_apply, applyList_bot, applyList_bot, div_bot]

theorem SafeTest.sup {n : Nat} {d e : Behavior} (hd : SafeTest n d) (he : SafeTest n e) :
    SafeTest n (d ⊔ e) := by
  intro x
  rw [sup_app, hd x, he x, sup_idem]

/-- The largest arity test is obtained by using TOP in all fields and
stopping after the BOT selector. -/
def arityTest (n : Nat) : Behavior :=
  Algebra.comp div (stackMap (List.replicate n ⊤ ++ [⊥]))

theorem arityTest_apply (n : Nat) (x : Behavior) :
    app (arityTest n) x = app div (app (applyList x (List.replicate n ⊤)) ⊥) := by
  rw [arityTest, Observation.Behavior.comp_apply, stackMap_apply, applyList_append, applyList]
  rfl

theorem arityTest_safe (n : Nat) : SafeTest n (arityTest n) := by
  simpa only [arityTest, List.ofFn_const, List.reverse_replicate] using
    safe_arity_test n (fun _ => ⊤) []

theorem div_applyList_top (x : Behavior) (n : Nat) :
    app div (applyList x (List.replicate n ⊤)) = app div x := by
  by_cases h : x = ⊥
  · rw [h, applyList_bot]
  · rw [div_eq_top_of_ne_bot h,
      div_eq_top_of_ne_bot (mt (applyList_top_eq_bot_iff n x).mp h)]

theorem arity_test_le (n : Nat) (fields : Fin n → Behavior) (tail : List Behavior) :
    Algebra.comp div (stackMap ((List.ofFn fields).reverse ++ ⊥ :: tail)) ≤ arityTest n := by
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp div (stackMap ((List.ofFn fields).reverse ++ ⊥ :: tail))) x ≤
    app (arityTest n) x
  rw [Observation.Behavior.comp_apply, stackMap_apply, applyList_append, applyList, arityTest_apply]
  have ht : ∀ (xs : List Behavior), List.Forall₂ (· ≤ ·) xs (List.replicate xs.length ⊤) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons a as ih => exact .cons _root_.le_top ih
  have hfields := ht (List.ofFn fields).reverse
  rw [List.length_reverse, List.length_ofFn] at hfields
  calc
    _ ≤ app div (applyList (app (applyList x (List.replicate n ⊤)) ⊥)
        (List.replicate tail.length ⊤)) :=
      app_mono le_rfl (applyList_mono₂ (app_mono (applyList_mono₂ le_rfl hfields) le_rfl) (ht tail))
    _ = _ := div_applyList_top _ _

def fieldSelectorTerm (n : Nat) (i : Fin n) (f : Term) : Term :=
  (Expr.app (.const f) (.var i.castSucc) : Expr (Fin (n + 1))).abstractAll

@[expose] def fieldSelector (n : Nat) (i : Fin n) (f : Term) : Behavior :=
  Algebra.denote (fieldSelectorTerm n i f)

theorem fieldSelector_def (n : Nat) (i : Fin n) (f : Term) :
    fieldSelector n i f = Algebra.denote (fieldSelectorTerm n i f) := rfl

theorem fieldSelector_apply (n : Nat) (i : Fin n) (f : Term)
    (x : Behavior) (fields : Fin n → Behavior) :
    applyList (app (fieldSelector n i f) x) (List.ofFn fields).reverse =
      app (Algebra.denote f) (fields i) := by
  have h := Expr.abstractAll_apply (.app (.const f) (.var i.castSucc)) (Fin.snoc fields x)
  rw [reverse_ofFn_snoc, applyList] at h
  change _ = Algebra.app (Algebra.denote f) (fields i)
  simpa only [fieldSelector, fieldSelectorTerm, Algebra.eval, Fin.snoc_castSucc] using h

/-- A field test ignores the payload. Its value is exactly the unary
discriminator applied to the selected field. -/
def fieldTest (n : Nat) (i : Fin n) (f : Term) (fields : Fin n → Behavior) : Behavior :=
  stackMap ((List.ofFn fields).reverse ++ [fieldSelector n i f])

theorem fieldTest_section (n : Nat) (i : Fin n) (f : Term)
    (fields : Fin n → Behavior) (x : Behavior) :
    app (fieldTest n i f fields) (app (pack n) x) = app (Algebra.denote f) (fields i) := by
  rw [fieldTest, stackMap_apply, section_apply, fieldSelector_apply]

theorem safe_field_test (n : Nat) (i : Fin n) (f : Term) (fields : Fin n → Behavior)
    (h : app (Algebra.denote f) (fields i) = ⊥) : SafeTest n (fieldTest n i f fields) := by
  intro x
  rw [fieldTest_section, h]

/-- The search example `λr s. r (λz. s BOT (s s))`. -/
def forgedFieldCallback : Term := Expr.closeFin
  ((.app (.var 1) (.app (.const .k) (.app (.app (.var 0) (.const .bottom))
    (.app (.var 0) (.var 0)))) : Expr (Fin 2)).bindFin.bindFin)

theorem forgedFieldCallback_apply (r s : Behavior) :
    app (app (Algebra.denote forgedFieldCallback) r) s =
      app r (app (Algebra.denote .k) (app (app s ⊥) (app s s))) := by
  simp only [forgedFieldCallback, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

/-- A single exact pair passes the observation missed by the small sample. -/
theorem forgedFieldCallback_top : app aConstructor (Algebra.denote forgedFieldCallback) = ⊤ := by
  let sec := pack 1
  let test := fieldTest 1 0 .div (fun _ => ⊥)
  let r := retraction 1 [test]
  have ht : SafeTest 1 test := safe_field_test 1 0 .div _ (by rw [denote_div, div_bot])
  have hr : Algebra.Admissible r sec :=
    (retraction_exact 1 [test] (by simpa only [List.mem_singleton, forall_eq])).le
  apply aBind_top_of_instance (Algebra.denote forgedFieldCallback) [] hr
  rw [applyList, forgedFieldCallback_apply]
  have hsec : app sec sec ≠ ⊥ := by
    intro hb
    have he := section_apply 1 sec (⊤ : Behavior) (fun _ => ⊥)
    change applyList (app sec sec) _ = _ at he
    rw [hb, applyList_bot, top_apply, applyList_top] at he
    exact _root_.bot_ne_top he
  have htest : app test (app (Algebra.denote .k) (app (app sec ⊥) (app sec sec))) = ⊤ := by
    change app (fieldTest 1 0 .div (fun _ => ⊥)) _ = _
    rw [fieldTest, stackMap_apply, List.ofFn_succ, List.ofFn_zero, List.reverse_singleton]
    simp only [List.singleton_append, applyList, k_apply]
    have he := section_apply 1 (⊥ : Behavior) (fieldSelector 1 0 .div) (fun _ => app sec sec)
    rw [fieldSelector_apply, denote_div, div_eq_top_of_ne_bot hsec] at he
    simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_singleton, List.singleton_append,
      applyList] using he
  exact _root_.le_top.antisymm (htest ▸ app_mono (test_le_retraction (by simp)) le_rfl)

end Hstar.ABindFieldBoxes
