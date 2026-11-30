module

import Mathlib.Data.List.Basic
public import Hstar.GenericABind.Denote
public import Hstar.BasicTypes
import Hstar.Semi
import Mathlib.Data.List.OfFn
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.ContextualLaws
import Hstar.GenericABind.FullAdequacy
public import Hstar.GenericABind.FreshSection
import Hstar.GenericABind.RetractionOrder

/-! Substitution-stable retraction rules for literal spines. The payload
and all forwarding tests retain the ambient de Bruijn variables. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior
open ReadbackScope (extend)
open ABindFieldBoxes

def Expr.lamMany {n : Nat} : (k : Nat) → Expr (n + k) → Expr n
  | 0, t => t
  | k + 1, t => t.lam.lamMany k

theorem Expr.denote_lamMany {n k : Nat} (t : Expr (n + k)) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (zs : Fin k → Behavior) :
    applyList ((t.lamMany k).denote atoms env) (List.ofFn zs).reverse =
      t.denote atoms (extend env zs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Expr.lamMany, List.ofFn_succ, List.reverse_cons, applyList_append, ih]
    exact Expr.denote_lam_apply _ _ _ _

theorem Expr.denote_foldl_app {n : Nat} (f : Expr n) (xs : List (Expr n))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (xs.foldl Expr.app f).denote atoms env =
      applyList (f.denote atoms env) (xs.map (fun x => x.denote atoms env)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, applyList, Expr.denote_app]

theorem Expr.denote_mono_env {n : Nat} (t : Expr n) (atoms : Atom → Behavior)
    {env env' : Fin n → Behavior} (h : ∀ i, env i ≤ env' i) :
    t.denote atoms env ≤ t.denote atoms env' := by
  induction t with
  | var i => exact h i
  | code c => simp only [Expr.denote_code, le_refl]
  | atom a => simp only [Expr.denote_atom, le_refl]
  | app _ _ hf hx => exact app_mono (hf h) (hx h)
  | join _ _ hf hx => simp only [Expr.denote_join]; exact sup_le_sup (hf h) (hx h)
  | lam b ih =>
    apply Algebra.le_of_app_le
    intro x
    change Behavior.app (b.lam.denote atoms env) x ≤ Behavior.app (b.lam.denote atoms env') x
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih (Fin.cases le_rfl h)
  | bind b ih =>
    rw [Expr.denote_bind, Expr.denote_bind]
    apply app_mono le_rfl
    apply Algebra.le_of_app_le
    intro r
    apply Algebra.le_of_app_le
    intro s
    change Behavior.app (Behavior.app (b.lam.lam.denote atoms env) r) s ≤
      Behavior.app (Behavior.app (b.lam.lam.denote atoms env') r) s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih (Fin.cases le_rfl (Fin.cases le_rfl h))

def sectionSpine {n k : Nat} (a : Nat) (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) : Expr n :=
  ((List.ofFn fields).reverse.foldl Expr.app ((.atom (.sec a) : Expr (n + k)).app payload)).lamMany k

def roundPayload {n k : Nat} (payload : Expr (n + k)) : Expr n :=
  payload.subst (extend Expr.var (fun _ : Fin k => .code .top))

def forwardField {n k : Nat} (i : Fin k) (field : Expr (n + k)) : Expr (n + 1) :=
  field.subst (extend (fun j => .var j.succ)
    (fun j => if j = i then .var 0 else .code .top))

def forwardObligation {n k : Nat} (i : Fin k) (field : Expr (n + k)) : Expr n :=
  ((.code (.ofTerm .rawSemi) : Expr n).app (forwardField i field).lam).app (.code (.ofTerm .bottom))

def spineResult {n k : Nat} (payload : Expr (n + k)) (fields : Fin k → Expr (n + k)) : Expr n :=
  (List.ofFn (fun i => forwardObligation i (fields i))).foldr Expr.join (roundPayload payload)

private theorem sectionSpine_apply {n k : Nat} (a : Nat) (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (zs : Fin k → Behavior) :
    applyList ((sectionSpine a payload fields).denote atoms env) (List.ofFn zs).reverse =
      applyList (app (atoms (.sec a)) (payload.denote atoms (extend env zs)))
        (List.ofFn (fun i => (fields i).denote atoms (extend env zs))).reverse := by
  simp only [sectionSpine, Expr.denote_lamMany, Expr.denote_foldl_app, Expr.denote_app,
    Expr.denote_atom, List.map_reverse, List.map_ofFn, Function.comp_def]

private theorem roundPayload_denote {n k : Nat} (payload : Expr (n + k))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (roundPayload payload).denote atoms env = payload.denote atoms (extend env (fun _ : Fin k => ⊤)) := by
  rw [roundPayload, Expr.denote_subst, ReadbackScope.extend_map]
  simp only [Expr.denote_var, Expr.denote_code]
  rfl

private theorem forwardField_apply {n k : Nat} (i : Fin k) (field : Expr (n + k))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (z : Behavior) :
    app ((forwardField i field).lam.denote atoms env) z =
      field.denote atoms (extend env (fun j => if j = i then z else ⊤)) := by
  rw [Expr.denote_lam_apply, forwardField, Expr.denote_subst, ReadbackScope.extend_map]
  congr 1
  funext j
  apply ReadbackScope.extend_rel Eq (fun _ => rfl) _ j
  intro x
  split <;> simp_all only [Expr.denote_var, Expr.denote_code, Fin.cases_zero]
  rfl

private def semiError (f : Behavior) : Behavior := app (app rawSemi f) ⊥

private theorem semiError_eq_bot {f : Behavior} (h : f ≤ Algebra.denote .identity) :
    semiError f = ⊥ := by
  apply le_antisymm _ _root_.bot_le
  have hb := app_mono (app_mono (le_refl rawSemi) h) (le_refl (⊥ : Behavior))
  unfold semiError
  rw [rawSemi_eq_semiCandidate, semiCandidate_identity, Behavior.identity_apply] at hb
  rw [rawSemi_eq_semiCandidate]
  exact hb

private theorem semiError_eq_top {f : Behavior} (h : ¬ f ≤ Algebra.denote .identity) :
    semiError f = ⊤ := by
  rw [semiError, rawSemi_eq_semiCandidate, semiCandidate_raise h, top_apply]

private theorem forwardObligation_denote {n k : Nat} (i : Fin k) (f : Expr (n + k))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (forwardObligation i f).denote atoms env =
      semiError ((forwardField i f).lam.denote atoms env) := by
  simp only [forwardObligation, Expr.denote_app, Expr.denote_code, semiError, ← Behavior.denote_eq, denote_bottom]
  rfl

private theorem denote_joinFold_le {n : Nat} (xs : List (Expr n)) (t : Expr n)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (z : Behavior) :
    (xs.foldr Expr.join t).denote atoms env ≤ z ↔
      t.denote atoms env ≤ z ∧ ∀ x ∈ xs, x.denote atoms env ≤ z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Expr.denote_join, sup_le_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨hx, ht, hxs⟩
      refine ⟨ht, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact hx
      · exact hxs _ hy
    · rintro ⟨ht, hxs⟩
      exact ⟨hxs x (.inl rfl), ht, fun y hy => hxs y (.inr hy)⟩

private theorem field_le_of_forwarding {n k : Nat} (i : Fin k) (field : Expr (n + k))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (zs : Fin k → Behavior)
    (h : (forwardField i field).lam.denote atoms env ≤ Algebra.denote .identity) :
    field.denote atoms (extend env zs) ≤ zs i := by
  have henv (j : Fin k) : zs j ≤ (if j = i then zs i else (⊤ : Behavior)) := by
    split
    · rename_i hj
      subst j
      exact le_rfl
    · exact _root_.le_top
  have happ := app_mono h (le_refl (zs i))
  rw [forwardField_apply, Behavior.identity_apply] at happ
  exact (field.denote_mono_env _ (ReadbackScope.extend_rel _ (fun _ => le_rfl) henv)).trans happ

private theorem retractSpine_upper {n k : Nat} (a : Nat) (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (hadm : Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) :
    app (atoms (.retract a)) ((sectionSpine a payload fields).denote atoms env) ≤
      (spineResult payload fields).denote atoms env := by
  classical
  by_cases hall : ∀ i, (forwardField i (fields i)).lam.denote atoms env ≤ Algebra.denote .identity
  · have hround : (spineResult payload fields).denote atoms env =
        (roundPayload payload).denote atoms env := by
      apply le_antisymm
      · apply (denote_joinFold_le ..).mpr
        refine ⟨le_rfl, ?_⟩
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        rw [forwardObligation_denote, semiError_eq_bot (hall i)]
        exact _root_.bot_le
      · exact ((denote_joinFold_le ..).mp le_rfl).1
    rw [hround, roundPayload_denote]
    apply le_trans (app_mono le_rfl ?_) ((Algebra.admissible_iff _ _).mp hadm _)
    apply le_of_applyList_fin k
    intro zs
    rw [sectionSpine_apply]
    apply applyList_mono₂
    · exact app_mono le_rfl (payload.denote_mono_env _ (ReadbackScope.extend_rel _ (fun _ => le_rfl) (fun _ => _root_.le_top)))
    · apply (ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr
      intro i
      exact field_le_of_forwarding i (fields i) atoms env zs (hall i)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have ht : (forwardObligation i (fields i)).denote atoms env ≤
        (spineResult payload fields).denote atoms env :=
      ((denote_joinFold_le _ (roundPayload payload) atoms env _).mp
        (le_refl ((spineResult payload fields).denote atoms env))).2 _
        (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [forwardObligation_denote, semiError_eq_top hi] at ht
    exact _root_.le_top.trans ht

private theorem pack_split (d k : Nat) (x selector : Behavior) (front : Fin k → Behavior) :
    applyList (app (pack (d + k)) x)
        ((List.ofFn front).reverse ++ List.replicate d ⊤ ++ [selector]) =
      applyList (app selector x)
        ((List.ofFn (Fin.append (fun _ : Fin d => (⊤ : Behavior)) front)).reverse) := by
  have he : (List.ofFn (Fin.append (fun _ : Fin d => (⊤ : Behavior)) front)).reverse =
      (List.ofFn front).reverse ++ List.replicate d ⊤ := by
    simp only [List.ofFn_add, Fin.append_left', Fin.append_right, List.reverse_append,
      List.ofFn_const, List.reverse_replicate]
  rw [← he, section_apply]

private def readFieldBody (d : Nat) {k : Nat} (i : Fin k) : Expr 2 :=
  let initial : List (Expr 2) :=
    (List.ofFn (fun j : Fin k => if j = i then .var 0 else .code .top)).reverse
  let selector := Expr.code (.ofTerm (fieldSelectorTerm (d + k) (i.natAdd d) .identity))
  (initial ++ List.replicate d (Expr.code .top) ++ [selector]).foldl Expr.app (.var 1)

private def forwardProbe (d : Nat) {k : Nat} (i : Fin k) : Behavior :=
  (((.code (.ofTerm .rawSemi) : Expr 1).app (readFieldBody d i).lam).app (.code .bot)).lam.evalClosed
    (fun _ => ⊥)

private theorem forwardProbe_apply (d : Nat) {k : Nat} (i : Fin k) (b : Behavior) :
    app (forwardProbe d i) b = semiError ((readFieldBody d i).lam.denote (fun _ => ⊥) (fun _ => b)) := by
  simp only [forwardProbe, Expr.evalClosed, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_code,
    semiError, ← Behavior.denote_eq]
  congr 3
  funext j
  exact Fin.cases rfl (fun l => Fin.elim0 l) j

private theorem readFieldBody_apply (d : Nat) {k : Nat} (i : Fin k) (b z : Behavior) :
    app ((readFieldBody d i).lam.denote (fun _ => ⊥) (fun _ => b)) z =
      applyList b ((List.ofFn (fun j : Fin k => if j = i then z else ⊤)).reverse ++
        List.replicate d ⊤ ++ [fieldSelector (d + k) (i.natAdd d) .identity]) := by
  rw [Expr.denote_lam_apply, readFieldBody, Expr.denote_foldl_app]
  simp only [List.map_append, List.map_reverse, List.map_ofFn, Function.comp_def, List.map_replicate,
    List.map_cons, List.map_nil, Expr.denote_var, Expr.denote_code, ← Behavior.denote_eq, fieldSelector_def]
  congr 5
  funext j
  split <;> simp only [Expr.denote_var, Fin.cases_zero, Expr.denote_code]
  rfl

private theorem forwardProbe_safe (d : Nat) {k : Nat} (i : Fin k) : SafeTest (d + k) (forwardProbe d i) := by
  intro x
  rw [forwardProbe_apply]
  apply semiError_eq_bot
  apply Algebra.le_of_app_le
  intro z
  change app ((readFieldBody d i).lam.denote _ _) z ≤ app (Algebra.denote .identity) z
  rw [readFieldBody_apply, pack_split, fieldSelector_apply, Fin.append_right, ite_eq_left rfl, Behavior.identity_apply]

private theorem forwardProbe_preservesJoin (d : Nat) {k : Nat} (i : Fin k) : PreservesJoin (forwardProbe d i) := by
  intro b c
  simp only [forwardProbe_apply, semiError, rawSemi_eq_semiCandidate]
  have he : (readFieldBody d i).lam.denote (fun _ => ⊥) (fun _ => b ⊔ c) =
      (readFieldBody d i).lam.denote (fun _ => ⊥) (fun _ => b) ⊔
        (readFieldBody d i).lam.denote (fun _ => ⊥) (fun _ => c) := by
    apply Behavior.ext
    intro z
    rw [sup_app, readFieldBody_apply, readFieldBody_apply, readFieldBody_apply, applyList_sup]
  rw [he, semiCandidate_preservesJoin, sup_app]

private theorem forwardProbe_spine (d : Nat) {n k : Nat} (a : Nat) (i : Fin k)
    (payload : Expr (n + k)) (fields : Fin k → Expr (n + k))
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (hsec : atoms (.sec a) = pack (d + k)) :
    app (forwardProbe d i) ((sectionSpine a payload fields).denote atoms env) =
      (forwardObligation i (fields i)).denote atoms env := by
  rw [forwardProbe_apply, forwardObligation_denote]
  congr 1
  apply Behavior.ext
  intro z
  rw [readFieldBody_apply, forwardField_apply, List.append_assoc, applyList_append,
    sectionSpine_apply, hsec, ← applyList_append, ← List.append_assoc, pack_split, fieldSelector_apply,
    Fin.append_right, Behavior.identity_apply]

private theorem decode_spine (d : Nat) {n k : Nat} (a : Nat) (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (hsec : atoms (.sec a) = pack (d + k)) :
    app (decode (d + k)) ((sectionSpine a payload fields).denote atoms env) =
      (roundPayload payload).denote atoms env := by
  rw [decode_apply, show List.replicate (d + k) (⊤ : Behavior) =
      (List.ofFn (fun _ : Fin k => (⊤ : Behavior))).reverse ++ List.replicate d ⊤ by
        simp only [List.ofFn_const, List.reverse_replicate, ← List.replicate_add, Nat.add_comm d k],
    List.append_assoc, applyList_append, sectionSpine_apply, hsec,
    ← applyList_append, ← List.append_assoc, pack_split, payloadSelector_apply, roundPayload_denote]

private def spineTests (a k budget : Nat) : Tests :=
  List.ofFn (fun i : Fin k => (a, forwardProbe ((Label.sec a).width budget - k) i))

private theorem spineTests_safe (a k budget : Nat) (h : k ≤ budget) :
    (spineTests a k budget).Safe budget := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  refine ⟨?_, forwardProbe_preservesJoin _ i⟩
  have hwidth := (Label.sec a).width_gt budget
  have hw : k ≤ (Label.sec a).width budget := by omega
  have hs := forwardProbe_safe ((Label.sec a).width budget - k) i
  rwa [Nat.sub_add_cancel hw] at hs

theorem contextual_retract_sectionSpine {n k : Nat} (a : Nat)
    (payload : Expr (n + k)) (fields : Fin k → Expr (n + k)) :
    let source := Expr.app (.atom (.retract a)) (sectionSpine a payload fields)
    let result := spineResult payload fields
    Less source result ∧ Less result source := by
  dsimp only
  constructor
  · apply SemanticLess.less_of_assigned_dominance assigned_dominance
    intro atoms hadm env
    exact retractSpine_upper a payload fields atoms env (hadm a)
  · apply less_of_enlarged_realizations assigned_dominance k (spineTests a k) (spineTests_safe a k)
    intro budget ts hk hs env
    let all := ts ++ spineTests a k budget
    let r := all.realize budget
    let atoms := atomValue budget r (fun _ => false)
    let d := (Label.sec a).width budget - k
    have hwidth := (Label.sec a).width_gt budget
    have hw : d + k = (Label.sec a).width budget := Nat.sub_add_cancel (by omega)
    have hsec : atoms (.sec a) = pack (d + k) := by
      change pack _ = pack _
      rw [hw]
    have hfit := Tests.realize_fits hs
    change (spineResult payload fields).denote atoms env ≤ app (r a) ((sectionSpine a payload fields).denote atoms env)
    apply (denote_joinFold_le ..).mpr
    constructor
    · rw [← decode_spine d a payload fields atoms env hsec, hw]
      exact app_mono ((flat_decode _).symm.le.trans (hfit.1 a)) le_rfl
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [← forwardProbe_spine d a i payload fields atoms env hsec]
      have hm : (a, forwardProbe d i) ∈ all :=
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact app_mono (hfit.2.1 _ hm) le_rfl

/-- Inserting the section of its retraction at the head of an inspected
spine increases the response. The head may use all the spine's binders.
A failed forwarding test raises the result to TOP. Otherwise the fields
are bounded by their corresponding variables and the head can be rounded
at all of those variables before applying the retraction. -/
private theorem contextual_retract_wrap_aligned {n k : Nat} (a : Nat) (m : Expr (n + k))
    (fields : Fin k → Expr (n + k)) :
    let r : Expr (n + k) := .atom (.retract a)
    let source := .app (.atom (.retract a)) (((List.ofFn fields).reverse.foldl Expr.app m).lamMany k)
    Less source (.app (.atom (.retract a)) (sectionSpine a (r.app m) fields)) := by
  dsimp only
  refine Less.trans ?_ (contextual_retract_sectionSpine a _ fields).2
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  rw [Expr.denote_app, Expr.denote_atom]
  classical
  by_cases hall : ∀ i, (forwardField i (fields i)).lam.denote atoms env ≤ Algebra.denote .identity
  · refine le_trans (app_mono le_rfl ?_) ((denote_joinFold_le ..).mp le_rfl).1
    change _ ≤ (roundPayload m).denote atoms env
    rw [roundPayload_denote]
    apply le_of_applyList_fin k
    intro zs
    rw [Expr.denote_lamMany, Expr.denote_foldl_app]
    simp only [List.map_reverse, List.map_ofFn, Function.comp_def]
    apply applyList_mono₂
    · exact m.denote_mono_env _ (ReadbackScope.extend_rel _ (fun _ => le_rfl) (fun _ => _root_.le_top))
    · apply (ReadbackScope.forall₂_reverse_ofFn _ _ _).mpr
      intro i
      exact field_le_of_forwarding i (fields i) atoms env zs (hall i)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have htop : (forwardObligation i (fields i)).denote atoms env ≤
        (spineResult ((Expr.atom (.retract a)).app m) fields).denote atoms env :=
      ((denote_joinFold_le _ _ atoms env _).mp le_rfl).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [forwardObligation_denote, semiError_eq_top hi] at htop
    exact _root_.le_top.trans htop

/-- On a closed ambient instance, the computed obligation is precisely
the fresh-pair forwarding test. -/
theorem forwardObligation_closed {k : Nat} (i : Fin k) (field : Expr (0 + k)) :
    Less (forwardObligation i field) (semiTest (forwardField i field)) ∧
      Less (semiTest (forwardField i field)) (forwardObligation i field) := by
  have h := semiTest_eq_rawSemi (forwardField i field)
  exact ⟨h.2, h.1⟩

theorem contextual_retract_topSpine {n k : Nat} (a : Nat) (args : List (Expr (n + k))) :
    let source := Expr.app (.atom (.retract a))
      ((args.foldl Expr.app (.code .top)).lamMany k)
    Less source (.code .top) ∧ Less (.code .top) source := by
  dsimp only
  refine ⟨contextual_le_top _, ?_⟩
  apply less_of_realized_assignments assigned_dominance
  intro budget ts hs env
  let atoms := atomValue budget (ts.realize budget) (fun _ => false)
  have htop : ((args.foldl Expr.app (.code .top)).lamMany k).denote atoms env = ⊤ := by
    apply le_antisymm _root_.le_top
    apply le_of_applyList_fin k
    intro zs
    rw [Expr.denote_lamMany, Expr.denote_foldl_app, Expr.denote_code]
    change applyList (⊤ : Behavior) _ ≤ applyList ⊤ _
    rw [applyList_top, applyList_top]
  rw [Expr.denote_app, Expr.denote_atom, Expr.denote_code, htop]
  exact ((Tests.realize_fits hs).top a).ge

/-- Only indices introduced by the operand's own lambdas are rigid here. -/
theorem contextual_retract_boundHead {n k : Nat} (a : Nat) (i : Fin (n + k))
    (hi : i.val < k) (args : List (Expr (n + k))) :
    let source := Expr.app (.atom (.retract a))
      ((args.foldl Expr.app (.var i)).lamMany k)
    Less source (.code .top) ∧ Less (.code .top) source := by
  dsimp only
  refine ⟨contextual_le_top _, ?_⟩
  let initial := List.replicate k (⊤ : Behavior)
  let probe := fun budget => clock initial ((Label.sec a).width budget) initial.length
  let tests : Nat → Tests := fun budget => [(a, stackMap (probe budget))]
  have hwidth (budget : Nat) (hb : k ≤ budget) :
      initial.length < (Label.sec a).width budget := by
    have h := (Label.sec a).width_gt budget
    simp only [initial, List.length_replicate]
    omega
  have hsafe (budget : Nat) (hb : k ≤ budget) : (tests budget).Safe budget := by
    apply Tests.safe_cons _ (stackMap_preservesJoin _) (Tests.safe_nil _)
    intro x
    rw [stackMap_apply, Packing.sec_bot _ (clock_kill _ _ _ (hwidth budget hb).le)]
  apply less_of_enlarged_realizations assigned_dominance k tests hsafe
  intro budget ts hb hs env
  let all := ts ++ tests budget
  let r := all.realize budget
  let atoms := atomValue budget r (fun _ => false)
  let x := ((args.foldl Expr.app (.var i)).lamMany k).denote atoms env
  have hfit := Tests.realize_fits hs
  have hm : (a, stackMap (probe budget)) ∈ all :=
    List.mem_append_right _ (by simp [tests])
  dsimp only
  rw [Expr.denote_code]
  change (⊤ : Behavior) ≤ app (r a) x
  refine le_trans ?_ (app_mono (hfit.2.1 _ hm) le_rfl)
  have hhead {n k : Nat} (env : Fin n → Behavior) (j : Fin (n + k)) (hj : j.val < k) :
      extend env (fun _ : Fin k => (⊤ : Behavior)) j = ⊤ := by
    induction k with
    | zero => omega
    | succ k ih =>
      refine Fin.cases (fun _ => rfl) (fun l hl => ?_) j hj
      exact ih l (by simpa using hl)
  have hx : applyList x initial = ⊤ := by
    rw [show initial = (List.ofFn (fun _ : Fin k => (⊤ : Behavior))).reverse by simp [initial]]
    dsimp only [x]
    rw [Expr.denote_lamMany, Expr.denote_foldl_app, Expr.denote_var, hhead env i hi, applyList_top]
  rw [stackMap_apply, ← List.take_append_drop initial.length (probe budget),
    show (probe budget).take initial.length = initial from clock_prefix _ _ _,
    applyList_append, hx, applyList_top]

private theorem literalMismatch_test (a b k len budget : Nat) (hk : k ≤ budget) (hl : len ≤ budget)
    (hm : b ≠ a ∨ len ≠ k + 1) :
    ∃ test : Behavior, Packing.SafeTest ((Label.sec a).width budget) test ∧ PreservesJoin test ∧
      ∀ (ts : Tests) (r : Nat → Behavior),
        ts.Fits budget r → ∀ (x : Behavior) (front : List Behavior),
          front.length = len →
          (applyList x (List.replicate k ⊤) =
            applyList (Packing.sec ((Label.sec b).width budget)) front) →
          app test x = ⊤ := by
  let head : Head := ⟨List.range k, some (.sec b), List.replicate len (.code .top)⟩
  let initial := List.replicate k (⊤ : Behavior)
  have ha : ¬ head.aligned (.sec a) := by
    simp only [head, Head.aligned, Label.atom, Label.payloadArity, List.length_range,
      List.length_replicate, Option.some.injEq, Atom.sec.injEq]
    exact fun h => hm.elim (fun hn => hn h.1) (fun hn => hn h.2)
  obtain ⟨probe, hp, hkill, htop⟩ := mismatch_probe budget (.sec a) head initial
    (by simp [initial, head]) (by simpa [head]) (by simpa [head]) ha
    (by intro i he; cases he)
  refine ⟨stackMap probe, ?_, stackMap_preservesJoin _, ?_⟩
  · intro x
    rw [stackMap_apply, Packing.sec_bot _ hkill]
  · intro ts r hfit x front hf hx
    rw [stackMap_apply, ← List.take_append_drop initial.length probe, hp, applyList_append]
    change applyList (applyList x (List.replicate k ⊤)) (probe.drop initial.length) = ⊤
    rw [hx, ← applyList_append]
    exact htop ts r (fun _ => false) front hfit (by simpa [head] using hf)

theorem contextual_retract_literalMismatch {n k : Nat} (a b : Nat) (args : List (Expr (n + k)))
    (hm : b ≠ a ∨ args.length ≠ k + 1) :
    let source := Expr.app (.atom (.retract a))
      ((args.foldl Expr.app (.atom (.sec b))).lamMany k)
    Less source (.code .top) ∧ Less (.code .top) source := by
  dsimp only
  classical
  refine ⟨contextual_le_top _, ?_⟩
  let lower := max k args.length
  have plans (budget : Nat) (hb : lower ≤ budget) :=
    literalMismatch_test a b k args.length budget (by omega) (by omega) hm
  let tests : Nat → Tests := fun budget =>
    if hb : lower ≤ budget then [(a, (plans budget hb).choose)] else []
  have hs (budget : Nat) (hb : lower ≤ budget) : (tests budget).Safe budget := by
    simp only [tests, dite_eq_left hb]
    exact Tests.safe_cons (plans budget hb).choose_spec.1 (plans budget hb).choose_spec.2.1
      (Tests.safe_nil _)
  apply less_of_enlarged_realizations assigned_dominance lower tests hs
  intro budget ts hb hsafe env
  let all := ts ++ tests budget
  let r := all.realize budget
  let atoms := atomValue budget r (fun _ => false)
  let x := ((args.foldl Expr.app (.atom (.sec b))).lamMany k).denote atoms env
  let test := (plans budget hb).choose
  have hm : (a, test) ∈ all := by
    apply List.mem_append_right
    simp [tests, hb, test]
  have hfit := Tests.realize_fits hsafe
  dsimp only
  rw [Expr.denote_code]
  change (⊤ : Behavior) ≤ app (r a) x
  refine le_trans ?_ (app_mono (hfit.2.1 _ hm) le_rfl)
  have ht := (plans budget hb).choose_spec.2.2 all r hfit x
    (args.map (fun t => t.denote atoms (extend env (fun _ => ⊤)))) (List.length_map _) ?_
  · exact ht.ge
  · rw [← List.reverse_replicate, ← List.ofFn_const]
    simp only [x, Expr.denote_lamMany, Expr.denote_foldl_app, Expr.denote_atom, atoms, atomValue]

/-- An inspected literal spine can wrap its head in a section of its
retraction. This holds for open heads and fields, at any arity and with
either a matching or a different inspecting name. -/
theorem contextual_retract_wrap_spine {n k : Nat} (a b : Nat) (m : Expr (n + k))
    (fields : List (Expr (n + k))) :
    let r : Expr (n + k) := .atom (.retract a)
    let s : Expr (n + k) := .atom (.sec a)
    let q : Expr n := .atom (.retract b)
    Less (q.app ((fields.foldl Expr.app m).lamMany k))
      (q.app ((fields.foldl Expr.app (s.app (r.app m))).lamMany k)) := by
  dsimp only
  by_cases h : b = a ∧ fields.length = k
  · obtain ⟨he, hk⟩ := h
    subst b
    let fs (i : Fin k) : Expr (n + k) := fields.reverse[i.val]'(by simp [hk])
    have hf : (List.ofFn fs).reverse = fields := by
      rw [← List.reverse_reverse fields]
      apply congrArg List.reverse
      apply List.ext_getElem
      · simp [hk]
      · intro i hi hj
        simp [fs]
    rw [← hf]
    exact contextual_retract_wrap_aligned a m fs
  · refine (contextual_le_top _).trans ?_
    exact (contextual_retract_literalMismatch (k := k) b a
      (((Expr.atom (.retract a)).app m) :: fields) (by
        by_cases he : a = b
        · right
          intro hl
          exact h ⟨he.symm, by simpa using hl⟩
        · exact Or.inl he)).2

/-- Bind the fresh pairs in reverse de Bruijn order, with section first
at each binder depth. -/
def Expr.bindPairs {n : Nat} : (k : Nat) → Expr (n + 2 * k) → Expr n
  | 0, t => t
  | k + 1, t => t.bind.bindPairs k

private def pairEnv {α : Type} {n : Nat} (env : Fin n → α) :
    {k : Nat} → (Fin k → α × α) → Fin (n + 2 * k) → α
  | 0, _ => env
  | _ + 1, pairs =>
    Fin.cases (pairs 0).2 (Fin.cases (pairs 0).1 (pairEnv env (fun i => pairs i.succ)))

private def pairIndices (n : Nat) : (k : Nat) →
    (Fin n → Fin (n + 2 * k)) × (Fin k → Fin (n + 2 * k) × Fin (n + 2 * k))
  | 0 => (id, Fin.elim0)
  | k + 1 =>
    let previous := pairIndices n k
    (fun i => (previous.1 i).succ.succ,
      Fin.cases (1, 0) (fun i => ((previous.2 i).1.succ.succ, (previous.2 i).2.succ.succ)))

private theorem pairEnv_ambient {α : Type} {n k : Nat} (env : Fin n → α)
    (pairs : Fin k → α × α) (i : Fin n) :
    pairEnv env pairs ((pairIndices n k).1 i) = env i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (fun j => pairs j.succ)

private theorem pairEnv_fields {α : Type} {n k : Nat} (env : Fin n → α)
    (pairs : Fin k → α × α) (i : Fin k) :
    (pairEnv env pairs ((pairIndices n k).2 i).1,
      pairEnv env pairs ((pairIndices n k).2 i).2) = pairs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => pairs j.succ) j

private theorem bindPairs_le_iff {n k : Nat} (t : Expr (n + 2 * k)) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (z : Behavior) :
    (t.bindPairs k).denote atoms env ≤ z ↔
      ∀ pairs : Fin k → Behavior × Behavior,
        (∀ i, Algebra.Admissible (pairs i).1 (pairs i).2) →
        t.denote atoms (pairEnv env pairs) ≤ z := by
  induction k with
  | zero =>
    exact ⟨fun h _ _ => h, fun h => h Fin.elim0 (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    rw [Expr.bindPairs, ih]
    have bind_le (rest : Fin k → Behavior × Behavior) :
        t.bind.denote atoms (pairEnv env rest) ≤ z ↔
          ∀ r s : Behavior, Algebra.Admissible r s →
            t.denote atoms (Fin.cases s (Fin.cases r (pairEnv env rest))) ≤ z := by
      rw [Expr.denote_bind]
      change applyList (app aConstructor _) [] ≤ z ↔ _
      rw [aConstructor_head_le_iff]
      simp only [applyList, Expr.denote_lam_apply]
      rfl
    constructor
    · intro h chosen hadm
      exact (bind_le (fun i => chosen i.succ)).mp (h _ (fun i => hadm i.succ))
        (chosen 0).1 (chosen 0).2 (hadm 0)
    · intro h rest hr
      apply (bind_le rest).mpr
      intro r s hadm
      exact h (Fin.cases (r, s) rest) (Fin.cases hadm hr)

private def sealSub {n : Nat} (k : Nat) : Fin (n + k) → Expr (n + 2 * k) :=
  let ids := pairIndices n k
  extend (fun i => .var (ids.1 i))
    (fun i => (.var (ids.2 i).2 : Expr (n + 2 * k)).app (.code .bot))

/-- Rebind all the seals around a matching response. Pair i supplies the
section used for variable i and the retraction that checks field i. -/
@[no_expose] def sealedSpineResult {n k : Nat} (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) : Expr n :=
  let response := (List.ofFn (fun i =>
    (.var ((pairIndices n k).2 i).1 : Expr (n + 2 * k)).app ((fields i).subst (sealSub k)))).foldr
      Expr.join (payload.subst (sealSub k))
  response.bindPairs k

private theorem sealSub_denote {n k : Nat} (t : Expr (n + k)) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (pairs : Fin k → Behavior × Behavior) :
    (t.subst (sealSub k)).denote atoms (pairEnv env pairs) =
      t.denote atoms (extend env (fun i => app (pairs i).2 ⊥)) := by
  rw [Expr.denote_subst, sealSub, ReadbackScope.extend_map]
  congr 1
  funext i
  apply ReadbackScope.extend_rel Eq _ _ i
  · intro j
    exact pairEnv_ambient env pairs j
  · intro j
    simp only [Expr.denote_app, Expr.denote_var, Expr.denote_code, (Prod.mk.inj (pairEnv_fields env pairs j)).2]
    rfl

private theorem semiError_le_iff (f z : Behavior) :
    semiError f ≤ z ↔
      ∀ r s : Behavior, Algebra.Admissible r s → app r (app f (app s ⊥)) ≤ z := by
  change applyList (app aConstructor (Algebra.denote .semiTransport)) [f, ⊥] ≤ z ↔ _
  rw [aConstructor_head_le_iff]
  simp only [applyList, semiTransport_apply, Behavior.comp_apply]

private theorem sealedSpineResult_denote {n k : Nat} (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (sealedSpineResult payload fields).denote atoms env = (spineResult payload fields).denote atoms env := by
  classical
  have char (z : Behavior) :
      (sealedSpineResult payload fields).denote atoms env ≤ z ↔
        (∀ pairs : Fin k → Behavior × Behavior,
          (∀ i, Algebra.Admissible (pairs i).1 (pairs i).2) →
            let seals := fun i => app (pairs i).2 ⊥
            payload.denote atoms (extend env seals) ≤ z ∧
              ∀ i, app (pairs i).1 ((fields i).denote atoms (extend env seals)) ≤ z) := by
    rw [sealedSpineResult, bindPairs_le_iff]
    simp only [denote_joinFold_le, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      Expr.denote_app, Expr.denote_var, sealSub_denote]
    have retracts (ps : Fin k → Behavior × Behavior) (i : Fin k) :=
      (Prod.mk.inj (pairEnv_fields env ps i)).1
    simp only [retracts]
  have spineChar (z : Behavior) :
      (spineResult payload fields).denote atoms env ≤ z ↔
        payload.denote atoms (extend env (fun _ : Fin k => ⊤)) ≤ z ∧
          ∀ i, semiError ((forwardField i (fields i)).lam.denote atoms env) ≤ z := by
    simp only [spineResult, denote_joinFold_le, roundPayload_denote, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, forwardObligation_denote]
  let topPair : Behavior × Behavior := (⊥, ⊤)
  have topAdm : Algebra.Admissible topPair.1 topPair.2 := by
    apply (Algebra.admissible_iff _ _).mpr
    intro x
    change app ⊥ (app topPair.2 x) ≤ x
    rw [bot_apply]
    exact _root_.bot_le
  have eqBound (z : Behavior) :
      (sealedSpineResult payload fields).denote atoms env ≤ z ↔
        (spineResult payload fields).denote atoms env ≤ z := by
    rw [char, spineChar]
    constructor
    · intro h
      refine ⟨?_, fun i => (semiError_le_iff _ _).mpr ?_⟩
      · simpa only [topPair, top_apply] using (h (fun _ => topPair) (fun _ => topAdm)).1
      · intro r s hadm
        let pairs := fun j : Fin k => if j = i then (r, s) else topPair
        have hs (j : Fin k) : Algebra.Admissible (pairs j).1 (pairs j).2 := by
          by_cases h : j = i <;> simp only [pairs, h, ite_true, ite_false] <;> assumption
        have hd := (h pairs hs).2 i
        rw [forwardField_apply]
        have eq : (fun j : Fin k => app (pairs j).2 ⊥) =
            (fun j => if j = i then app s ⊥ else ⊤) := by
          funext j
          by_cases h : j = i <;> simp only [pairs, topPair, h, ite_true, ite_false, top_apply]
        simpa only [pairs, ite_eq_left rfl, eq] using hd
    · rintro ⟨hx, hf⟩ pairs hadm
      refine ⟨(payload.denote_mono_env atoms (ReadbackScope.extend_rel _ (fun _ => le_rfl)
        (fun _ => _root_.le_top))).trans hx, fun i => ?_⟩
      have hb := (semiError_le_iff _ _).mp (hf i) (pairs i).1 (pairs i).2 (hadm i)
      rw [forwardField_apply] at hb
      refine (app_mono le_rfl ((fields i).denote_mono_env atoms
        (ReadbackScope.extend_rel _ (fun _ => le_rfl) (fun j => ?_)))).trans hb
      by_cases h : j = i
      · simp [h]
      · simpa only [h, ite_false] using (_root_.le_top : app (pairs j).2 ⊥ ≤ ⊤)
  exact ((eqBound _).mpr le_rfl).antisymm ((eqBound _).mp le_rfl)

/-- The fresh-pair readback of a matching spine has the same contextual
behavior as its retraction, with one shared choice per sealed field. -/
theorem contextual_retract_sealedSpine {n k : Nat} (a : Nat) (payload : Expr (n + k))
    (fields : Fin k → Expr (n + k)) :
    let source := Expr.app (.atom (.retract a)) (sectionSpine a payload fields)
    let result := sealedSpineResult payload fields
    Less source result ∧ Less result source := by
  have he := contextual_eq_of_denote assigned_dominance (sealedSpineResult_denote payload fields)
  have hs := contextual_retract_sectionSpine a payload fields
  exact ⟨hs.1.trans he.2, he.1.trans hs.2⟩

end Hstar.GenericABind
