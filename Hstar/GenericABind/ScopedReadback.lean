module

import Mathlib.Data.List.Basic
public import Hstar.GenericABind.Scoped
import Hstar.GenericABind.Projection
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.Reducer
public import Mathlib.Tactic.ToAdditive

/-! Open readback for nominal rigid names. Pair names remain shared when
a head branch is read back inside the lambdas of its inspecting operand. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

/-- Reify selected rigid names, leaving pair names untouched. -/
def Expr.replaceRigids {n : Nat} (σ : Nat → Expr n) : Expr n → Expr n
  | .var i => .var i
  | .code c => .code c
  | .atom (.rigid a) => σ a
  | .atom (.retract a) => .atom (.retract a)
  | .atom (.sec a) => .atom (.sec a)
  | .app f x => .app (f.replaceRigids σ) (x.replaceRigids σ)
  | .join f x => .join (f.replaceRigids σ) (x.replaceRigids σ)
  | .lam b => .lam (b.replaceRigids (fun i => (σ i).rename Fin.succ))
  | .bind b => .bind (b.replaceRigids (fun i => ((σ i).rename Fin.succ).rename Fin.succ))

private def rigidAssignment {n : Nat} (σ : Nat → Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) : Atom → Behavior
  | .rigid a => (σ a).denote atoms env
  | .retract a => atoms (.retract a)
  | .sec a => atoms (.sec a)

private theorem Expr.denote_replaceRigids {n : Nat} (t : Expr n) (σ : Nat → Expr n)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (t.replaceRigids σ).denote atoms env = t.denote (rigidAssignment σ atoms env) env := by
  induction t with
  | var | code => rfl
  | atom a => cases a <;> rfl
  | app _ _ hf hx => simp only [Expr.replaceRigids, Expr.denote_app, hf, hx]
  | join _ _ hf hx => simp only [Expr.replaceRigids, Expr.denote_join, hf, hx]
  | lam b ih =>
    apply ext
    intro x
    rw [Expr.replaceRigids, Expr.denote_lam_apply, Expr.denote_lam_apply, ih]
    congr 1
    funext a
    cases a with
    | rigid i =>
      simp only [rigidAssignment, Expr.denote_rename, Fin.cases_succ]
    | retract | sec => rfl
  | bind b ih =>
    rw [Expr.replaceRigids, Expr.denote_bind, Expr.denote_bind]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, ih]
    congr 1
    funext a
    cases a with
    | rigid i =>
      simp only [rigidAssignment, Expr.denote_rename, Fin.cases_succ]
    | retract | sec => rfl

/-- Read a closed runtime expression in a scope for its rigid names. -/
def Expr.readRigids {n : Nat} (t : Expr 0) (σ : Nat → Expr n) : Expr n :=
  (t.rename Fin.elim0).replaceRigids σ

private theorem Expr.denote_readRigids {n : Nat} (t : Expr 0) (σ : Nat → Expr n)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (t.readRigids σ).denote atoms env = t.denote (rigidAssignment σ atoms env) Fin.elim0 := by
  rw [Expr.readRigids, Expr.denote_replaceRigids, Expr.denote_rename]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Enter a lambda that binds the selected rigid name. -/
def pushRigid {n : Nat} (σ : Nat → Expr n) (z : Nat) : Nat → Expr (n + 1) :=
  fun i => if i = z then .var 0 else (σ i).rename Fin.succ

private def roundAssignment (atoms : Atom → Behavior) (zs : List Nat) : Atom → Behavior
  | .rigid i => if i ∈ zs then ⊤ else atoms (.rigid i)
  | .sec i => atoms (.sec i)
  | .retract i => atoms (.retract i)

private theorem denote_round_atoms {n : Nat} (t : Expr n) (zs : List Nat)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    (t.round zs).denote atoms env = t.denote (roundAssignment atoms zs) env := by
  induction t with
  | var | code => rfl
  | atom a =>
    cases a with
    | rigid i =>
      by_cases hi : i ∈ zs
      · simp only [Expr.round, hi, ite_true, Expr.denote_code, Expr.denote_atom, roundAssignment]
        rfl
      · simp [Expr.round, hi, Expr.denote_atom, roundAssignment]
    | retract | sec => rfl
  | app _ _ hf hx => simp only [Expr.round, Expr.denote_app, hf, hx]
  | join _ _ hf hx => simp only [Expr.round, Expr.denote_join, hf, hx]
  | lam _ ih =>
    apply ext
    intro x
    rw [Expr.round, Expr.denote_lam_apply, Expr.denote_lam_apply, ih]
  | bind _ ih =>
    rw [Expr.round, Expr.denote_bind, Expr.denote_bind]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, ih]

/-- Abstract a list of rigid names in outer-to-inner order. -/
def readLambdas {n : Nat} (σ : Nat → Expr n) (t : Expr 0) : List Nat → Expr n
  | [] => t.readRigids σ
  | z :: zs => (readLambdas (pushRigid σ z) t zs).lam

private theorem readLambdas_round {n : Nat} (σ : Nat → Expr n) (t : Expr 0) (zs : List Nat)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    applyList ((readLambdas σ t zs).denote atoms env) (List.replicate zs.length ⊤) =
      ((t.round zs).readRigids σ).denote atoms env := by
  induction zs generalizing n with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, applyList, readLambdas,
      Expr.denote_readRigids, denote_round_atoms]
    congr 1
    funext a
    cases a <;> simp [roundAssignment]
  | cons z zs ih =>
    rw [List.length_cons, List.replicate_succ, applyList, readLambdas, Expr.denote_lam_apply, ih]
    simp only [Expr.denote_readRigids, denote_round_atoms]
    congr 1
    funext a
    cases a with
    | sec | retract => rfl
    | rigid i =>
      by_cases hi : i ∈ zs
      · simp [roundAssignment, hi]
      · by_cases he : i = z
        · simp [roundAssignment, rigidAssignment, pushRigid, he, Expr.denote_var]
        · simp [roundAssignment, rigidAssignment, pushRigid, he, hi, Expr.denote_rename, Fin.cases_succ]

def Head.term (h : Head) : Expr 0 :=
  h.args.foldl Expr.app (h.atom.elim (.code .top) Expr.atom)

/-- Read back an exposure with its leading rigid names re-abstracted.
The remaining rigid names are read in the ambient scope. -/
def Head.readback {n : Nat} (h : Head) (σ : Nat → Expr n) : Expr n :=
  readLambdas σ h.term h.binders

private theorem denote_foldl_readRigids {n : Nat} (σ : Nat → Expr n)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (f : Expr 0) (xs : List (Expr 0)) :
    ((xs.foldl Expr.app f).readRigids σ).denote atoms env =
      applyList ((f.readRigids σ).denote atoms env) (xs.map (fun t => (t.readRigids σ).denote atoms env)) := by
  simp only [Expr.denote_readRigids, Expr.denote_foldl_app]

private theorem retract_readback_payload {n : Nat} (a : Nat) (σ : Nat → Expr n)
    (zs : List Nat) (payload : Expr 0) (fields : List (Expr 0)) (hlen : fields.length = zs.length) :
    Less ((payload.round zs).readRigids σ)
      ((Expr.atom (.retract a)).app ((⟨zs, some (.sec a), payload :: fields⟩ : Head).readback σ)) := by
  apply less_of_enlarged_realizations assigned_dominance zs.length (fun _ => []) (fun b _ => Tests.safe_nil b)
  intro budget ts hbudget hs env
  let r := (ts ++ []).realize budget
  let atoms := atomValue budget r (fun _ => false)
  let w := (Label.sec a).width budget
  suffices h : ((payload.round zs).readRigids σ).denote atoms env ≤
      app (r a) (((⟨zs, some (.sec a), payload :: fields⟩ : Head).readback σ).denote atoms env) by
    exact h
  refine le_trans ?_ (app_mono ((Tests.realize_fits hs).1 a) le_rfl)
  have hw : zs.length ≤ w := by
    have hw := (Label.sec a).width_gt budget
    dsimp only [w]
    omega
  let tail := List.replicate (w - zs.length) (⊤ : Behavior)
  have hrep : List.replicate w (⊤ : Behavior) = List.replicate zs.length ⊤ ++ tail := by
    rw [← List.replicate_add, Nat.add_sub_of_le hw]
  let inputs := (fields.map fun t => ((t.round zs).readRigids σ).denote atoms env) ++ tail
  have hi : inputs.length = w := by
    simp only [inputs, tail, List.length_append, List.length_map, List.length_replicate, hlen]
    exact Nat.add_sub_of_le hw
  obtain ⟨values, hvalues⟩ := ReadbackScope.exists_reverse_ofFn inputs hi
  rw [flat_decode, decode_apply, hrep, List.append_assoc, applyList_append, Head.readback,
    readLambdas_round]
  change _ ≤ applyList (((payload :: fields).foldl Expr.app (.atom (.sec a))).round zs |>.readRigids σ
    |>.denote atoms env) (tail ++ [payloadSelector w])
  have hterm (f : Expr 0) (xs : List (Expr 0)) :
      (xs.foldl Expr.app f).round zs = (xs.map (Expr.round zs)).foldl Expr.app (f.round zs) := by
    induction xs generalizing f with
    | nil => rfl
    | cons x xs ih => exact ih (f.app x)
  rw [hterm, denote_foldl_readRigids]
  simp only [List.map_cons, List.map_map, Function.comp_def, applyList]
  rw [← applyList_append, ← List.append_assoc]
  change _ ≤ applyList (app (pack w) (((payload.round zs).readRigids σ).denote atoms env))
    (inputs ++ [payloadSelector w])
  rw [← hvalues, section_apply, payloadSelector_apply]

private theorem pushRigid_at {n : Nat} (σ : Nat → Expr n) (next : Nat)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (x : Behavior) :
    rigidAssignment (pushRigid σ next) atoms (Fin.cases x env) (.rigid next) = x := by
  simp [rigidAssignment, pushRigid, Expr.denote_var]

private theorem pushRigid_agree {n : Nat} (σ : Nat → Expr n) (next : Nat)
    (atoms : Atom → Behavior) (env : Fin n → Behavior) (x : Behavior)
    (a : Atom) (ha : a.index < next) :
    rigidAssignment (pushRigid σ next) atoms (Fin.cases x env) a =
      rigidAssignment σ atoms env a := by
  cases a with
  | rigid i =>
    have hn : i ≠ next := Nat.ne_of_lt ha
    simp only [pushRigid, hn, ite_false, rigidAssignment, Expr.denote_rename, Fin.cases_succ]
  | sec | retract => rfl

private theorem readRigids_le {n : Nat} (σ : Nat → Expr n) {t u : Expr 0}
    (h : ∀ atoms : Atom → Behavior,
      (∀ a, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) →
      t.denote atoms Fin.elim0 ≤ u.denote atoms Fin.elim0) :
    Less (t.readRigids σ) (u.readRigids σ) := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms hadm env
  simp only [Expr.denote_readRigids]
  exact h _ hadm

private theorem readRigids_foldl {n : Nat} (σ : Nat → Expr n) (f : Expr 0) (xs : List (Expr 0)) :
    (xs.foldl Expr.app f).readRigids σ = (xs.map (fun x => x.readRigids σ)).foldl Expr.app (f.readRigids σ) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (f.app x)

private theorem LiveStack.foldl {next : Nat} {f : Expr 0} {xs : List (Expr 0)} (hf : LiveAt next f)
    (hx : LiveStack next xs) : LiveAt next (xs.foldl Expr.app f) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih => exact ih (.app hf hx.head) hx.tail

private theorem readRigids_lambda {n next : Nat} (σ : Nat → Expr n) {b : Expr 1}
    (hb : LiveAt next b) :
    Less (((b.beta (.atom (.rigid next))).readRigids (pushRigid σ next)).lam)
      (b.lam.readRigids σ) := by
  apply (contextual_eq_of_denote assigned_dominance ?_).1
  intro atoms env
  apply ext
  intro x
  rw [Expr.denote_lam_apply, Expr.denote_readRigids, Expr.denote_beta, Expr.denote_lam_apply,
    Expr.denote_atom, Expr.denote_readRigids, Expr.denote_lam_apply, pushRigid_at]
  exact hb.denote_congr_atoms (pushRigid_agree σ next atoms env x) _

private theorem readRigids_eta {n next : Nat} (σ : Nat → Expr n) {f : Expr 0}
    (hf : LiveAt next f) :
    Less (((f.app (.atom (.rigid next))).readRigids (pushRigid σ next)).lam)
      (f.readRigids σ) := by
  apply (contextual_eq_of_denote assigned_dominance ?_).1
  intro atoms env
  apply ext
  intro x
  rw [Expr.denote_lam_apply, Expr.denote_readRigids, Expr.denote_app,
    Expr.denote_atom, Expr.denote_readRigids, pushRigid_at]
  exact congrArg (fun value : Behavior => app value x)
    (hf.denote_congr_atoms (ctor := aConstructor) (pushRigid_agree σ next atoms env x) _)

def ReadbackBound (next : Nat) (t : Expr 0) (xs : List (Expr 0)) (h : Head) : Prop :=
  ∀ {n : Nat} (σ : Nat → Expr n), LiveAt next t → LiveStack next xs → h.atom.isSome →
    Less (h.readback σ) ((xs.foldl Expr.app t).readRigids σ)

/-- A branch that exposes an atom can be read back below its source.
Leading lambdas bind precisely the names allocated during that exposure.
A payload chosen by a nested retraction retains the ambient rigid
environment and rounds just the binders of its own inspected operand. -/
theorem Exposes.readback_le {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) : ReadbackBound next t xs h := by
  refine Exposes.rec (motive_1 := fun next t xs _ h _ => ReadbackBound next t xs h)
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _ _ _ hh
    cases hh
  · intro _ _ _ _ _ _ _ _ _
    exact Less.refl _
  · intro _ _ _ _ _ _ _ ih _ σ ht hx hh
    cases ht with
    | app hf ha => exact ih σ hf (.cons ha hx) hh
  · intro _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ (.code _) (.cons (.code _) hx) hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    exact le_rfl
  · intro _ _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head))
      hx.tail.tail.tail hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [show ∀ f g x : Behavior, Behavior.app (Behavior.app (Behavior.app (ofCode .s) f) g) x = Behavior.app (Behavior.app f x) (Behavior.app g x)
      from Algebra.s_apply]
  · intro _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ hx.head hx.tail.tail hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .k) x) y = x from Behavior.k_apply]
  · intro _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ hx.head hx.tail hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [primitive_i_eq, Behavior.identity_apply]
  · intro _ _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail hh).trans
      (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [primitive_b_eq, show ∀ f g x : Behavior,
      Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) f) g) x = Behavior.app f (Behavior.app g x) from Algebra.b_apply]
  · intro _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail hh).trans
      (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [primitive_w_eq, show ∀ f x : Behavior,
      Behavior.app (Behavior.app (Algebra.denote .w) f) x = Behavior.app (Behavior.app f x) x from Algebra.w_apply]
  · intro _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ hx.head hx.tail.tail hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .j) x) y = x ⊔ y from Behavior.j_apply]
    exact applyList_mono le_sup_left _
  · intro _ _ _ _ _ _ _ ih _ σ _ hx hh
    refine (ih σ hx.tail.head hx.tail.tail hh).trans (readRigids_le σ ?_)
    intro atoms _
    simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
    rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .j) x) y = x ⊔ y from Behavior.j_apply]
    exact applyList_mono le_sup_right _
  · intro _ _ _ _ _ _ _ ih _ σ ht hx hh
    cases ht with
    | join hf hg =>
      refine (ih σ hf hx hh).trans (readRigids_le σ ?_)
      intro atoms _
      rw [Expr.denote_foldl_app, Expr.denote_foldl_app, Expr.denote_join]
      exact applyList_mono le_sup_left _
  · intro _ _ _ _ _ _ _ ih _ σ ht hx hh
    cases ht with
    | join hf hg =>
      refine (ih σ hg hx hh).trans (readRigids_le σ ?_)
      intro atoms _
      rw [Expr.denote_foldl_app, Expr.denote_foldl_app, Expr.denote_join]
      exact applyList_mono le_sup_right _
  · intro next c xs _ h _ _ ih _ σ ht hx hh
    have hx' := (hx.weaken (Nat.le_succ next)).append
      (.cons (.atom (.rigid next) (Nat.lt_succ_self next)) (.nil _))
    have h := (ih (pushRigid σ next) (.code c) hx' hh).lam
    rw [List.foldl_append] at h
    exact h.trans (readRigids_eta σ (hx.foldl ht))
  · intro _ b x _ _ _ _ ih _ σ ht hx hh
    cases ht with
    | lam hb =>
      refine (ih σ (hb.beta hx.head) hx.tail hh).trans (readRigids_le σ ?_)
      intro atoms _
      simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_beta, Expr.denote_app]
      exact le_rfl
  · intro next b _ h _ ih _ σ ht _ hh
    cases ht with
    | lam hb =>
      have hl := (hb.weaken (Nat.le_succ _)).beta (LiveAt.atom (.rigid next) (Nat.lt_succ_self _))
      exact (ih (pushRigid σ next) hl (.nil _) hh).lam.trans (readRigids_lambda σ hb)
  · intro next b xs _ h _ ih _ σ ht hx hh
    cases ht with
    | bind hb =>
      refine (ih σ hb.openPair (hx.weaken (Nat.le_succ next)) hh).trans (readRigids_le σ ?_)
      intro atoms hadm
      rw [Expr.denote_foldl_app, Expr.denote_foldl_app]
      exact applyList_mono (b.denote_openPair_le next atoms (hadm next)) _
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hh
    cases hh
  · intro _ a _ xs _ _ zs payload fields _ exposed hlen _ ih₁ ih₂ _ σ _ hx hh
    have hscope := exposed.live hx.head (.nil _)
    have h := ih₂ σ (hscope.args.head.round zs) (hx.tail.weaken hscope.advance) hh
    have harg := ih₁ σ hx.head (.nil _) rfl
    have hl := (retract_readback_payload a σ zs payload fields hlen).trans
      ((Less.refl (.atom (.retract a))).app harg)
    have htail := hl.foldl_app (xs.map (fun x => x.readRigids σ))
    rw [readRigids_foldl] at h
    rw [readRigids_foldl, List.map_cons, List.foldl_cons]
    exact h.trans htail
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh
    cases hh
  · intros; trivial
  · intros; trivial

private theorem cast_readRigids {n m : Nat} (h : n = m) (σ : Nat → Expr n) (t : Expr 0) :
    cast (congrArg Expr h) (t.readRigids σ) = t.readRigids (fun i => cast (congrArg Expr h) (σ i)) := by
  cases h
  rfl

private theorem cast_lam {n m : Nat} (h : n = m) (t : Expr (n + 1)) :
    (cast (congrArg Expr (congrArg (· + 1) h)) t).lam = cast (congrArg Expr h) t.lam := by
  cases h
  rfl

private theorem lamMany_lam {n k : Nat} (t : Expr (n + 1 + k)) :
    (t.lamMany k).lam = (cast (congrArg Expr (show n + 1 + k = n + (k + 1) by omega)) t).lamMany (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (t.lam.lamMany k).lam =
      (Expr.lam (cast (congrArg Expr
        (show n + 1 + (k + 1) = n + ((k + 1) + 1) by omega)) t)).lamMany (k + 1)
    rw [cast_lam (show n + 1 + k = n + (k + 1) by omega)]
    exact ih t.lam

private theorem cast_rename_closed {n m : Nat} (h : n = m) (t : Expr 0) :
    cast (congrArg Expr h) (t.rename Fin.elim0) = t.rename Fin.elim0 := by
  cases h
  rfl

private theorem readLambdas_literal {n : Nat} (σ : Nat → Expr n) (zs : List Nat) :
    ∃ τ : Nat → Expr (n + zs.length),
      (∀ t : Expr 0, readLambdas σ t zs = (t.readRigids τ).lamMany zs.length) ∧
      ∀ d ∉ zs, ∀ f : Expr 0, σ d = f.rename Fin.elim0 → τ d = f.rename Fin.elim0 := by
  induction zs generalizing n with
  | nil => exact ⟨σ, fun _ => rfl, fun _ _ _ h => h⟩
  | cons z zs ih =>
    obtain ⟨τ, hτ, hclosed⟩ := ih (pushRigid σ z)
    let h : n + 1 + zs.length = n + (z :: zs).length := by simp; omega
    refine ⟨fun i => cast (congrArg Expr h) (τ i), ?_, ?_⟩
    · intro t
      rw [readLambdas, hτ]
      have he := lamMany_lam (t.readRigids τ)
      rw [cast_readRigids h τ t] at he
      exact he
    · intro d hd f hf
      have hn : d ≠ z := fun h => hd (h ▸ List.mem_cons_self)
      have hrest : d ∉ zs := fun h => hd (List.mem_cons_of_mem _ h)
      have hp : pushRigid σ z d = f.rename Fin.elim0 := by
        simp only [pushRigid, hn, ite_false, hf, Expr.rename_closed]
      change cast (congrArg Expr h) (τ d) = f.rename Fin.elim0
      rw [hclosed d hrest f hp, cast_rename_closed h f]

private theorem Less.lamMany {n k : Nat} {t u : Expr (n + k)} (h : Less t u) :
    Less (t.lamMany k) (u.lamMany k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lam

/-- The function that wraps an argument in the section of its retraction. -/
def unitFunction (a : Nat) : Expr 0 :=
  Expr.lam (.app (.atom (.sec a)) (.app (.atom (.retract a)) (.var 0)))

/-- A head occurrence of an opaque marker reached through a finite
inspection can be replaced by the identity in a lower approximation of
the marked program. The actual program interprets the marker as the unit
function. This comparison retains every binder introduced by the operand. -/
theorem contextual_retract_cut_unit {n next last d : Nat} {t m : Expr 0}
    (a b : Nat) (σ : Nat → Expr n) (zs : List Nat) (fields : List (Expr 0))
    (run : Exposes next t [] last ⟨zs, some (.rigid d), m :: fields⟩)
    (ht : LiveAt next t) (hd : d ∉ zs) (hσ : σ d = (unitFunction a).rename Fin.elim0) :
    Less ((Expr.atom (.retract b)).app (readLambdas σ (fields.foldl Expr.app m) zs))
      ((Expr.atom (.retract b)).app (t.readRigids σ)) := by
  obtain ⟨τ, hτ, hclosed⟩ := readLambdas_literal σ zs
  have htag : (Expr.atom (.rigid d) : Expr 0).readRigids τ = (unitFunction a).rename Fin.elim0 :=
    hclosed d hd _ hσ
  have hr := run.readback_le σ ht (.nil _) rfl
  change Less (readLambdas σ ((m :: fields).foldl Expr.app (.atom (.rigid d))) zs) (t.readRigids σ) at hr
  rw [hτ, readRigids_foldl, List.map_cons, List.foldl_cons, htag] at hr
  rw [hτ, readRigids_foldl]
  refine (contextual_retract_wrap_spine a b _ _).trans ((Less.refl _).app ?_)
  refine Less.trans ?_ hr
  apply Less.lamMany
  apply Less.foldl_app
  have hb := contextual_beta (Expr.app (.atom (.sec a)) (.app (.atom (.retract a)) (.var 0))) (m.readRigids τ)
  exact hb.2

/-- If inspection demands the marked function itself, its lambda adds
one binder and its section supplies only the payload. The inspecting
retraction can therefore reject by arity, even for the same pair. -/
theorem contextual_retract_bare_unit {n next last d : Nat} {t : Expr 0}
    (a b : Nat) (σ : Nat → Expr n) (zs : List Nat)
    (run : Exposes next t [] last ⟨zs, some (.rigid d), []⟩)
    (ht : LiveAt next t) (hd : d ∉ zs) (hσ : σ d = (unitFunction a).rename Fin.elim0) :
    Less (.code .top) ((Expr.atom (.retract b)).app (t.readRigids σ)) := by
  obtain ⟨τ, hτ, hclosed⟩ := readLambdas_literal σ zs
  have htag : (Expr.atom (.rigid d) : Expr 0).readRigids τ = (unitFunction a).rename Fin.elim0 :=
    hclosed d hd _ hσ
  have hr := run.readback_le σ ht (.nil _) rfl
  change Less (readLambdas σ (.atom (.rigid d)) zs) (t.readRigids σ) at hr
  rw [hτ, htag] at hr
  have hne : ([((Expr.atom (.retract a)).app (.var 0))] : List (Expr (n + (zs.length + 1)))).length ≠
      (zs.length + 1) + 1 := by simp
  have htop := (contextual_retract_literalMismatch b a _ (.inr hne)).2
  change Less (.code .top) ((Expr.atom (.retract b)).app (((unitFunction a).rename Fin.elim0).lamMany zs.length))
    at htop
  exact htop.trans ((Less.refl _).app hr)

end Hstar.GenericABind
