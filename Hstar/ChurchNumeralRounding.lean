module

public import Hstar.ChurchNumeralCast
import Hstar.ChurchNumeralData
import Hstar.BohmStrictness
public import Hstar.PolynomialCasts
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-!
# Exact Church rounding for applicative Böhm bodies

A padded exact pair detects wrong head arities at every relevant node.
The same pair handles missing and extra arguments, including errors below
joins. A logical relation bounds every admissible transport by the repair.
-/

@[expose] public section

namespace Hstar.ChurchNumeral

open Observation (Behavior)
open Observation.Behavior

private def probeArgs (n : Nat) : List Behavior :=
  List.replicate n ⊤ ++ [⊥, ⊤]

def arityRetractTerm (n : Nat) : Term := Expr.closeFin
  ((((List.replicate n (Expr.const .top) ++ [Expr.const .bottom, Expr.const .top]).foldl Expr.app
    (.var 0)) : Expr (Fin 1)).bindFin)

def aritySectionTerm (n : Nat) : Term :=
  .join (Polynomial.constantTerm (n + 2)) (.app .k (.app (Polynomial.constantTerm n) .div))

def arityRetract (n : Nat) : Behavior := Algebra.denote (arityRetractTerm n)
def aritySection (n : Nat) : Behavior := Algebra.denote (aritySectionTerm n)

private theorem arityRetract_apply (n : Nat) (v : Behavior) :
    app (arityRetract n) v = applyList v (probeArgs n) := by
  simp only [arityRetract, arityRetractTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Expr.eval_foldl_app, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
    Algebra.eval, Fin.cases_zero, denote_top, denote_bottom, probeArgs]

private theorem aritySection_apply (n : Nat) (v : Behavior) :
    app (aritySection n) v = Polynomial.constant (n + 2) v ⊔ Polynomial.constant n div := by
  change app (app (app (Algebra.denote .j) (Algebra.denote (Polynomial.constantTerm (n + 2))))
    (app (Algebra.denote .k) (app (Algebra.denote (Polynomial.constantTerm n)) (Algebra.denote .div)))) v = _
  rw [Observation.Behavior.j_apply, sup_app, k_apply, Polynomial.constantTerm_apply,
    Polynomial.constantTerm_apply, denote_div]

private theorem arity_cancel (n : Nat) (x : Behavior) :
    app (arityRetract n) (app (aritySection n) x) = x := by
  rw [arityRetract_apply, aritySection_apply, applyList_sup]
  have he := Polynomial.apply_constant_prefix (n + 2) x (probeArgs n) [] (by simp [probeArgs])
  simp only [List.append_nil, applyList] at he
  rw [he, probeArgs, Polynomial.apply_constant_prefix _ _ _ _ (List.length_replicate ..)]
  change x ⊔ app (app div ⊥) ⊤ = x
  rw [div_bot, bot_apply, sup_bot_eq]

private theorem arity_admissible (n : Nat) : Algebra.Admissible (arityRetract n) (aritySection n) :=
  (Algebra.admissible_iff _ _).mpr (fun x => (arity_cancel n x).le)

private theorem arity_over (n : Nat) (x : Behavior) (xs : List Behavior)
    (hp : 0 < xs.length) (hn : xs.length ≤ n) :
    app (arityRetract n) (applyList (app (aritySection n) x) xs) = ⊤ := by
  rw [arityRetract_apply, ← applyList_append, aritySection_apply, applyList_sup]
  have hl : n = (n - xs.length) + (xs.length - 1 + 1) := by omega
  have he : probeArgs n = List.replicate (n - xs.length) ⊤ ++
      ⊤ :: (List.replicate (xs.length - 1) ⊤ ++ [⊥, ⊤]) := by
    unfold probeArgs
    conv_lhs => rw [hl]
    rw [← List.replicate_append_replicate, List.replicate_succ, List.append_assoc, List.cons_append]
  rw [he, ← List.append_assoc]
  rw [Polynomial.apply_constant_prefix n div (xs ++ List.replicate (n - xs.length) ⊤) _
    (by simp; omega)]
  change _ ⊔ applyList (app div ⊤) _ = ⊤
  rw [div_top, applyList_top, sup_top_eq]

private def liftHandler (r s h : Behavior) : Behavior := Algebra.comp s (Algebra.comp h r)

private theorem liftHandler_apply (r s h v : Behavior) :
    app (liftHandler r s h) v = app s (app h (app r v)) := by
  rw [liftHandler, Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]

private theorem arity_under (n : Nat) (h : Behavior) :
    app (arityRetract n) (liftHandler (arityRetract n) (aritySection n) h) = ⊤ := by
  have hlen : (List.replicate n (⊤ : Behavior) ++ [⊥]).length = n + 1 := by simp
  cases he : List.replicate n (⊤ : Behavior) ++ [⊥] with
  | nil => simp [he] at hlen
  | cons y ys =>
    rw [he, List.length_cons] at hlen
    have hlen : ys.length = n := by omega
    have ha : probeArgs n = y :: (ys ++ [⊤]) := by
      rw [probeArgs, show ([⊥, ⊤] : List Behavior) = [⊥] ++ [⊤] from rfl,
        ← List.append_assoc, he, List.cons_append]
    rw [arityRetract_apply, ha, applyList, liftHandler_apply, aritySection_apply,
      applyList_sup, Polynomial.apply_constant_prefix _ _ _ _ hlen]
    change _ ⊔ app div ⊤ = ⊤
    rw [div_top, sup_top_eq]

/-- A finite repair certificate. Extra arguments at rejected heads may be
arbitrary Böhm trees, since the arity test does not evaluate them. -/
inductive ApplicativeRound (n : Nat) : Bohm 2 → Tree → Prop
  | bot : ApplicativeRound n .bot .bot
  | top : ApplicativeRound n .top .top
  | zero : ApplicativeRound n (.head 0 .nil) .zero
  | succ {b t} : ApplicativeRound n b t → ApplicativeRound n (.head 1 (.cons b .nil)) (.succ t)
  | join {a b u v} : ApplicativeRound n a u → ApplicativeRound n b v →
      ApplicativeRound n (.join a b) (.join u v)
  | overZero (xs : BohmArgs 2) (hp : 0 < xs.elems.length) (hn : xs.elems.length ≤ n) :
      ApplicativeRound n (.head 0 xs) .top
  | bareSucc : ApplicativeRound n (.head 1 .nil) .top
  | overSucc (b : Bohm 2) (xs : BohmArgs 2) (hp : 0 < xs.elems.length) (hn : xs.elems.length ≤ n) :
      ApplicativeRound n (.head 1 (.cons b xs)) .top

private def env₂ (h x : Behavior) : Fin 2 → Behavior := Fin.cases x (Fin.cases h Fin.elim0)

private theorem body_bot (h x : Behavior) : Tree.bot.body.denote (env₂ h x) = ⊥ := denote_bottom
private theorem body_top (h x : Behavior) : Tree.top.body.denote (env₂ h x) = ⊤ := denote_top

private theorem ApplicativeRound.rel {n : Nat} {b : Bohm 2} {t : Tree}
    (hb : ApplicativeRound n b t) {r s : Behavior} (hadm : Algebra.Admissible r s) (h x : Behavior) :
    Hereditary.Rel s atom (b.denote (env₂ (liftHandler r s h) (app s x))) (t.body.denote (env₂ h x)) := by
  induction hb with
  | bot =>
    rw [Bohm.denote_bot]
    exact Hereditary.Rel.bot _ _ _
  | top | overZero | bareSucc | overSucc =>
    rw [body_top]
    exact Hereditary.Rel.top _ _ _
  | zero => exact Or.inl le_rfl
  | @succ b t hb ih =>
    rw [Bohm.denote_head_values]
    change Hereditary.Rel s atom (app (liftHandler r s h) (b.denote _)) (app h (t.body.denote _))
    rw [liftHandler_apply]
    exact Or.inl (app_mono le_rfl (app_mono le_rfl ((Hereditary.rel_action atom hadm).1 _ _ ih)))
  | join _ _ ha hb =>
    rw [Bohm.denote_join]
    exact ha.join hb

private theorem ApplicativeRound.realizes {n : Nat} {b : Bohm 2} {t : Tree}
    (hb : ApplicativeRound n b t) (h x : Behavior) :
    app (arityRetract n) (b.denote (env₂
      (liftHandler (arityRetract n) (aritySection n) h) (app (aritySection n) x))) =
      t.body.denote (env₂ h x) := by
  induction hb with
  | bot => rw [Bohm.denote_bot, body_bot, arityRetract_apply, applyList_bot]
  | top => rw [Bohm.denote_top, body_top, arityRetract_apply, applyList_top]
  | zero => exact arity_cancel n x
  | @succ b t hb ih =>
    rw [Bohm.denote_head_values]
    change app (arityRetract n) (app (liftHandler _ _ h) (b.denote _)) = app h (t.body.denote _)
    rw [liftHandler_apply, arity_cancel, ih]
  | join _ _ ha hb =>
    rw [Bohm.denote_join, arityRetract_apply, applyList_sup,
      ← arityRetract_apply, ← arityRetract_apply, ha, hb]
    rfl
  | overZero xs hp hn =>
    rw [Bohm.denote_head_values, body_top]
    apply arity_over
    · rwa [BohmArgs.values_elems, List.length_map]
    · rwa [BohmArgs.values_elems, List.length_map]
  | bareSucc =>
    rw [Bohm.denote_head_values, body_top]
    exact arity_under n h
  | overSucc b xs hp hn =>
    rw [Bohm.denote_head_values, body_top]
    change app (arityRetract n) (applyList (app (liftHandler _ _ h) (b.denote _)) (xs.values _)) = ⊤
    rw [liftHandler_apply]
    apply arity_over
    · rwa [BohmArgs.values_elems, List.length_map]
    · rwa [BohmArgs.values_elems, List.length_map]

private theorem source_apply (b : Bohm 2) (h x : Behavior) :
    app (app (b.bindAll.denote Fin.elim0) h) x = b.denote (env₂ h x) :=
  Bohm.denote_bindAll b (env₂ h x)

/-- The raw output of a certified finite body is its exact Church-tree
repair. The lower bound uses one exact pair for every branch. -/
theorem ApplicativeRound.raw_eq {n : Nat} {b : Bohm 2} {t : Tree}
    (hb : ApplicativeRound n b t) :
    app raw (b.bindAll.denote Fin.elim0) = t.term.denote Fin.elim0 := by
  let f := b.bindAll.denote Fin.elim0
  let v := t.term.denote Fin.elim0
  apply le_antisymm
  · apply (raw_head_le_iff f v []).mpr
    intro r s hadm
    apply le_of_app_le
    intro h
    apply le_of_app_le
    intro x
    change app (app (app (Hereditary.action typeCode r s).1 f) h) x ≤ app (app v h) x
    rw [transport_apply, Tree.term_apply, source_apply]
    exact (Hereditary.rel_action atom hadm).1 _ _ (hb.rel hadm h x)
  · have he : app (Hereditary.action typeCode (arityRetract n) (aritySection n)).1 f = v := by
      apply ext
      intro h
      apply ext
      intro x
      rw [transport_apply, Tree.term_apply, source_apply]
      exact hb.realizes h x
    change v ≤ app raw f
    rw [← he]
    exact Hereditary.transport_le_raw typeCode (arity_admissible n) f

/-- A balanced head can replace an answer binder instead of forwarding it. -/
def nonForwardingBody : Bohm 2 := .kon (.head 0 (.cons .top .nil))

/-- The arity pair accepts this balanced head even though the raw cast
rejects it. A full repair must also check the forwarded arguments. -/
theorem arity_only_misses_nonForwarding (n : Nat) :
    app (Hereditary.action typeCode (arityRetract (n + 1)) (aritySection (n + 1))).1
        (nonForwardingBody.bindAll.denote Fin.elim0) = Tree.zero.term.denote Fin.elim0 ∧
      app raw (nonForwardingBody.bindAll.denote Fin.elim0) = ⊤ := by
  constructor
  · apply ext
    intro h
    apply ext
    intro x
    rw [transport_apply, Tree.term_apply, source_apply, arityRetract_apply,
      probeArgs, List.replicate_succ, List.cons_append, applyList,
      nonForwardingBody, Bohm.denote_kon_apply, Bohm.denote_head_values]
    change applyList (app (app (aritySection (n + 1)) x) (Bohm.top.denote (env₂
      (liftHandler _ _ h) (app (aritySection (n + 1)) x))))
      (List.replicate n ⊤ ++ [⊥, ⊤]) = x
    rw [Bohm.denote_top]
    have he := arity_cancel (n + 1) x
    rwa [arityRetract_apply, probeArgs, List.replicate_succ, List.cons_append, applyList] at he
  · apply raw_eq_top_of_invalid
    intro hv
    have h := hv (Algebra.denote .identity)
    rw [source_apply] at h
    have he : nonForwardingBody.denote (env₂
        (app (Algebra.denote .k) (Algebra.denote .identity)) (Algebra.denote .identity)) = ⊤ := by
      apply ext
      intro y
      rw [nonForwardingBody, Bohm.denote_kon_apply, Bohm.denote_head_values]
      change app (Algebra.denote .identity)
        (Bohm.top.denote (env₂ (app (Algebra.denote .k) (Algebra.denote .identity))
          (Algebra.denote .identity))) = app ⊤ y
      rw [Bohm.denote_top, Observation.Behavior.identity_apply, top_apply]
    rw [he] at h
    have hh := app_mono h (le_refl (⊥ : Behavior))
    rw [top_apply, Observation.Behavior.identity_apply] at hh
    exact not_le_of_gt bot_lt_top hh

end Hstar.ChurchNumeral
