module

public import Hstar.Polynomial.Erasure
import Hstar.Head.SpineInversion
public import Hstar.BasicTypes
import Hstar.ArgumentMasks
import Hstar.ArityJoin
import Hstar.ExactArityClashes
import Hstar.Semi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2
import Hstar.GenericHeadTests

/-! Polynomial repair on variable-headed normal forms with arbitrary
programs in the argument slots. The arguments can have infinite behavior.
The handler and answer binders are explicit in the source syntax. -/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior Code HeadExpr)
open Observation.Behavior
open ReadbackScope (extend old bound)

/-- A variable-headed spine under n lambda binders. -/
structure HeadProgram (n : Nat) where
  head : Fin n
  args : List (HeadExpr (Fin n))

/-- Split the source lambda prefix into handler and answer binders. -/
abbrev ProgramHead (m k : Nat) := HeadProgram (m + k)

def HeadProgram.term {n : Nat} (p : HeadProgram n) : Term :=
  ((p.args.map HeadExpr.toExpr).foldl Expr.app (.var p.head)).abstractAll

theorem HeadProgram.apply {n : Nat} (p : HeadProgram n) (env : Fin n → Behavior) :
    applyList (Algebra.denote p.term) (List.ofFn env).reverse =
      applyList (env p.head) (p.args.map (HeadExpr.eval env)) := by
  rw [HeadProgram.term, Expr.abstractAll_apply, Expr.eval_foldl_app]
  simp only [Algebra.eval, List.map_map, Function.comp_def, HeadExpr.eval_toExpr]

theorem ProgramHead.apply {m k : Nat} (p : ProgramHead m k) (env : Fin m → Behavior)
    (zs : Fin k → Behavior) :
    applyList (applyList (Algebra.denote p.term) (List.ofFn env).reverse) (List.ofFn zs).reverse =
      applyList (extend env zs p.head) (p.args.map (HeadExpr.eval (extend env zs))) := by
  rw [← applyList_append, ← reverse_ofFn_extend, HeadProgram.apply]

private def AnswerBoundProgram {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k) : Prop :=
  ∀ (z : Behavior) (zs : Fin k → Behavior),
    applyList (eraseEnv arity k z zs p.head) (p.args.map (HeadExpr.eval (eraseEnv arity k z zs))) ≤
      applyList z (List.ofFn zs).reverse

private theorem ProgramHead.answerBound {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (h : Valid arity (Algebra.denote p.term)) : AnswerBoundProgram arity p := by
  intro z zs
  have hh := applyList_mono (h z) (List.ofFn zs).reverse
  rwa [ProgramHead.apply] at hh

private theorem old_or_bound {m k : Nat} (v : Fin (m + k)) :
    (∃ i : Fin m, v = old k i) ∨ ∃ j : Fin k, v = bound m k j := by
  induction k with
  | zero => exact Or.inl ⟨v, rfl⟩
  | succ k ih =>
    refine Fin.cases (Or.inr ⟨0, rfl⟩) (fun v => ?_) v
    rcases ih v with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, congrArg Fin.succ hi⟩
    · exact Or.inr ⟨j.succ, congrArg Fin.succ hj⟩

private def erasureSub {m : Nat} (arity : Fin m → Nat) (k : Nat) :
    Fin (m + k) → HeadExpr (Fin (k + 1)) :=
  extend (fun i => .app (.const (.ofTerm (constantTerm (arity i)))) (.var (Fin.last k)))
    (fun j => .var j.castSucc)

private theorem erasureSub_eval {m : Nat} (arity : Fin m → Nat) (k : Nat)
    (env : Fin (k + 1) → Behavior) :
    (fun i => (erasureSub arity k i).eval env) =
      eraseEnv arity k (env (Fin.last k)) (fun j => env j.castSucc) := by
  rw [erasureSub, ReadbackScope.extend_map, eraseEnv]
  congr 1
  funext i
  simp only [HeadExpr.eval, ← Behavior.denote_eq, constantTerm_apply]

private theorem erased_args {m k : Nat} (arity : Fin m → Nat)
    (args : List (HeadExpr (Fin (m + k)))) (env : Fin (k + 1) → Behavior) :
    (args.map (fun t => t.substVars (erasureSub arity k))).map (HeadExpr.eval env) =
      args.map (HeadExpr.eval (eraseEnv arity k (env (Fin.last k)) (fun j => env j.castSucc))) := by
  simp only [List.map_map, Function.comp_def, HeadExpr.eval_substVars, erasureSub_eval]

private theorem ProgramHead.isHandler {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (h : AnswerBoundProgram arity p) : ∃ i, p.head = old k i := by
  rcases old_or_bound p.head with hh | ⟨j, hj⟩
  · exact hh
  · let as := p.args.map (fun t => t.substVars (erasureSub arity k))
    have hh (env : Fin (k + 1) → Behavior) :
        applyList (env j.castSucc) (as.map (HeadExpr.eval env)) ≤
          applyList (env (Fin.last k)) ((etaPending k).map env) := by
      rw [erased_args]
      have hb := h (env (Fin.last k)) (fun j => env j.castSucc)
      rw [hj, eraseEnv, ReadbackScope.extend_bound] at hb
      simpa only [eraseEnv, etaPending, List.map_reverse, List.map_ofFn, Function.comp_def] using hb
    exact (Fin.castSucc_ne_last j (head_spine_inversion k j.castSucc as hh).1).elim

private theorem ProgramHead.argumentCount {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (i : Fin m) (hi : p.head = old k i) (h : AnswerBoundProgram arity p) :
    p.args.length = arity i + k := by
  let len := p.args.length
  apply (constant_spine_arity_eq (arity i + k) len ?_).symm
  intro x
  have hb := h (constant (k + len) x) (fun _ => ⊤)
  rw [hi, eraseEnv, ReadbackScope.extend_old] at hb
  have he : constant (arity i) (constant (k + len) x) = constant (arity i + k + len) x := by
    unfold constant
    rw [← Function.iterate_add_apply, Nat.add_assoc]
  rw [he] at hb
  unfold constant at hb
  rw [raise_iterate_applyList_partial _ _ _ (by simp only [List.length_map]; omega),
    List.length_map, List.ofFn_const, List.reverse_replicate,
    raise_iterate_applyList_partial _ _ _ (by simp only [List.length_replicate]; omega),
    List.length_replicate] at hb
  convert hb using 1 <;> congr 2 <;> dsimp [len] <;> omega

/-- A valid program head selects a handler and supplies the payload and
answer arguments at their required lengths. -/
theorem ProgramHead.valid_shape {m k : Nat} (a : Fin m → Nat) (p : ProgramHead m k)
    (hv : Valid a (Algebra.denote p.term)) :
    ∃ j, p.head = old k j ∧ p.args.length = a j + k := by
  have hb := p.answerBound a hv
  obtain ⟨j, hj⟩ := p.isHandler a hb
  exact ⟨j, hj, p.argumentCount a j hj hb⟩

/-- A selected handler with the right payload count and bounded forwarding
arguments passes erasure. -/
theorem ProgramHead.valid_of_forwarding {m k : Nat} (a : Fin m → Nat) (q : ProgramHead m k)
    (j : Fin m) (hj : q.head = old k j) (hl : q.args.length = a j + k)
    (ht : ∀ z (zs : Fin k → Behavior),
      List.Forall₂ (· ≤ ·) ((q.args.drop (a j)).map (HeadExpr.eval (eraseEnv a k z zs)))
        (List.ofFn zs).reverse) : Valid a (Algebra.denote q.term) := by
  intro z
  apply le_of_applyList_fin k
  intro zs
  rw [ProgramHead.apply, hj, ReadbackScope.extend_old]
  change applyList (constant (a j) z)
    (q.args.map (HeadExpr.eval (eraseEnv a k z zs))) ≤ _
  rw [← List.take_append_drop (a j) q.args, List.map_append, apply_constant_prefix]
  · exact applyList_mono₂ le_rfl (ht z zs)
  · simp [hl]

private theorem ProgramHead.tailBound {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (i : Fin m) (hi : p.head = old k i) (h : AnswerBoundProgram arity p)
    (env : Fin m → Behavior) (zs : Fin k → Behavior) :
    List.Forall₂ (· ≤ ·) ((p.args.drop (arity i)).map (HeadExpr.eval (extend env zs)))
      (List.ofFn zs).reverse := by
  let as := p.args.drop (arity i)
  let es := as.map (fun t => t.substVars (erasureSub arity k))
  have hlen := p.argumentCount arity i hi h
  have hb (target : Fin (k + 1) → Behavior) :
      applyList (target (Fin.last k)) (es.map (HeadExpr.eval target)) ≤
        applyList (target (Fin.last k)) ((etaPending k).map target) := by
    rw [erased_args]
    let er := eraseEnv arity k (target (Fin.last k)) (fun j => target j.castSucc)
    have hh := h (target (Fin.last k)) (fun j => target j.castSucc)
    rw [hi, eraseEnv, ReadbackScope.extend_old] at hh
    change applyList (constant (arity i) (target (Fin.last k))) (p.args.map (HeadExpr.eval er)) ≤ _ at hh
    conv at hh => lhs; rw [← List.take_append_drop (arity i) p.args, List.map_append]
    rw [apply_constant_prefix _ _ _ _ (by rw [List.length_map, List.length_take]; omega)] at hh
    simpa only [etaPending, List.map_reverse, List.map_ofFn, Function.comp_def] using hh
  have hv := (head_spine_inversion k (Fin.last k) es hb).2 (Fin.snoc zs ⊤)
  rw [erased_args, etaPending_values] at hv
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hv
  have he : ∀ v, extend env zs v ≤ eraseEnv arity k ⊤ zs v := by
    apply ReadbackScope.extend_rel
    · intro j
      rw [constant_top]
      exact _root_.le_top
    · intro j
      exact le_rfl
  apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hv.length_eq)
  intro idx hleft hright
  simp only [List.get_eq_getElem, List.getElem_map]
  have hr := hv.get (by simpa only [List.length_map] using hleft) hright
  simp only [List.get_eq_getElem, List.getElem_map] at hr
  exact ((as[idx]'(by simpa only [List.length_map] using hleft)).eval_mono he).trans hr

def programPayloadTerm {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (args : List (HeadExpr (Fin (m + k)))) : Term :=
  ((args.map (fun t => substExpr (payloadSectionExpr arity k) t.toExpr)).foldl Expr.app
    (.var i.castSucc)).abstractAll

private theorem programPayloadTerm_apply {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (args : List (HeadExpr (Fin (m + k)))) (s : Behavior) (env : Fin m → Behavior) :
    applyList (app (Algebra.denote (programPayloadTerm arity i args)) s) (List.ofFn env).reverse =
      applyList (env i) (args.map (HeadExpr.eval
        (extend (handlers arity (paddedSection k s) env) (fun _ => ⊤)))) := by
  have he := Expr.abstractAll_apply
    ((args.map (fun t => substExpr (payloadSectionExpr arity k) t.toExpr)).foldl Expr.app
      (.var i.castSucc)) (Fin.snoc env s)
  rw [reverse_ofFn_snoc, applyList, Expr.eval_foldl_app] at he
  simpa only [programPayloadTerm, Algebra.eval, Fin.snoc_castSucc, List.map_map, Function.comp_def,
    eval_substExpr, payloadSectionExpr_eval, HeadExpr.eval_toExpr] using he

private theorem programPayloadTerm_top {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (args : List (HeadExpr (Fin (m + k)))) (env : Fin m → Behavior) :
    applyList (app (Algebra.denote (programPayloadTerm arity i args)) ⊤) (List.ofFn env).reverse =
      applyList (env i) (args.map (HeadExpr.eval (fun _ => ⊤))) := by
  rw [programPayloadTerm_apply, paddedSection_top]
  have hh : handlers arity ⊤ env = fun _ => ⊤ := funext (fun j => post_top (arity j) (env j))
  rw [hh]
  have he : extend (fun _ : Fin m => (⊤ : Behavior)) (fun _ : Fin k => ⊤) = fun _ => ⊤ := by
    funext v
    rcases old_or_bound v with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ReadbackScope.extend_old _ _ _
    · exact ReadbackScope.extend_bound _ _ _
  rw [he]

/-- Repair reads only the constructor tag and the finite argument spine.
The untyped programs in payload positions are copied with TOP substituted
for every handler and answer variable. -/
def repairProgramHead {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k) : Term :=
  if hv : k ≤ p.head.val then
    let i : Fin m := ⟨p.head.val - k, by have h := p.head.isLt; omega⟩
    .app (programPayloadTerm arity i (p.args.take (arity i))) .top
  else .bottom

private theorem repairProgramHead_handler {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (i : Fin m) (hi : p.head = old k i) :
    repairProgramHead arity p = .app (programPayloadTerm arity i (p.args.take (arity i))) .top := by
  have hv : (old k i).val = k + i.val := by
    clear p hi
    induction k with
    | zero => simp only [old, Nat.zero_add]
    | succ k ih =>
      change (old k i).val + 1 = k + 1 + i.val
      rw [ih]
      omega
  have hk : k ≤ p.head.val := by rw [hi, hv]; omega
  simp only [repairProgramHead, dite_eq_left hk]
  have he : (⟨p.head.val - k, by have h := p.head.isLt; omega⟩ : Fin m) = i := by
    apply Fin.ext
    change p.head.val - k = i.val
    rw [hi, hv, Nat.add_sub_cancel_left]
  rw [he]

private theorem map_eval_le {n : Nat} (args : List (HeadExpr (Fin n))) {env env' : Fin n → Behavior}
    (h : ∀ i, env i ≤ env' i) :
    List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) (args.map (HeadExpr.eval env')) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun t _ => t.eval_mono h))

private theorem ProgramHead.round_upper {m k : Nat} (arity : Fin m → Nat) (p : ProgramHead m k)
    (i : Fin m) (hi : p.head = old k i) (h : AnswerBoundProgram arity p)
    (s : Behavior) (env : Fin m → Behavior) :
    applyList (Algebra.denote p.term) (List.ofFn (handlers arity s env)).reverse ≤
      app s (applyList (Algebra.denote (repairProgramHead arity p)) (List.ofFn env).reverse) := by
  apply le_of_applyList_fin k
  intro zs
  rw [ProgramHead.apply, hi, ReadbackScope.extend_old, repairProgramHead_handler arity p i hi]
  rw [Algebra.denote.eq_4, denote_top]
  change _ ≤ applyList (app s (applyList
    (app (Algebra.denote (programPayloadTerm arity i (p.args.take (arity i)))) ⊤)
    (List.ofFn env).reverse)) (List.ofFn zs).reverse
  rw [programPayloadTerm_top]
  conv_lhs => rw [← List.take_append_drop (arity i) p.args, List.map_append, applyList_append]
  have hl := p.argumentCount arity i hi h
  rw [show handlers arity s env i = app (post (arity i) s) (env i) from rfl,
    post_apply (arity i) s (env i) _ (by rw [List.length_map, List.length_take]; omega)]
  exact applyList_mono₂ (app_mono le_rfl (applyList_mono₂ le_rfl (map_eval_le _ (fun _ => _root_.le_top))))
    (p.tailBound arity i hi h _ _)

private theorem ProgramHead.round_lower {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (p : ProgramHead m k) (i : Fin m) (hi : p.head = old k i)
    (hlen : p.args.length = arity i + k) :
    Algebra.denote (repairProgramHead arity p) ≤ app cast.raw (Algebra.denote p.term) := by
  rw [repairProgramHead_handler arity p i hi]
  rw [Algebra.denote.eq_4, denote_top]
  apply le_of_exact_sections
  intro q hq he
  let pair := composePair q (lowerRaiseIter k)
  have hs : pair.2 = paddedSection k q.2 := by
    apply Behavior.ext
    intro x
    change app (Algebra.comp (lowerRaiseIter k).2 q.2) x = _
    rw [Behavior.comp_apply, lowerRaiseIter_section, paddedSection_apply]
    rfl
  have eq : app (Algebra.denote (programPayloadTerm arity i (p.args.take (arity i)))) q.2 =
      app (cast.transport pair.1 pair.2) (Algebra.denote p.term) := by
    apply eq_of_applyList_fin m
    intro env
    rw [programPayloadTerm_apply, cast.transport_apply, hs]
    change _ = app (Algebra.comp q.1 (lowerRaiseIter k).1)
      (applyList (Algebra.denote p.term) (List.ofFn (handlers arity (paddedSection k q.2) env)).reverse)
    rw [Behavior.comp_apply, lowerRaiseIter_apply, ← List.reverse_replicate,
      ← List.ofFn_const, ProgramHead.apply, hi, ReadbackScope.extend_old]
    conv_rhs => rw [← List.take_append_drop (arity i) p.args, List.map_append, applyList_append]
    rw [show handlers arity (paddedSection k q.2) env i =
        app (post (arity i) (paddedSection k q.2)) (env i) from rfl,
      post_apply (arity i) _ (env i) _ (by rw [List.length_map, List.length_take]; omega),
      paddedSection_apply]
    rw [show applyList (constant k _) _ = _ from raise_iterate_applyList k _ _
      (by rw [List.length_map, List.length_drop, hlen]; omega)]
    have hc := congrArg (fun f => app f (applyList (env i)
      ((p.args.take (arity i)).map (HeadExpr.eval
        (extend (handlers arity (paddedSection k q.2) env) (fun _ => ⊤)))))) he
    simpa only [Behavior.comp_apply, Behavior.identity_apply] using hc.symm
  rw [eq]
  exact cast.transport_le (hq.comp (lowerRaiseIter_generated k)).admissible _

/-- Exact repair for any handler-saturated head normal form, including
arbitrary (possibly divergent or infinitary) programs in all argument slots. -/
theorem Cast.repairProgramHead_spec {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (p : ProgramHead m k) :
    app cast.raw (Algebra.denote p.term) =
      Algebra.denote (repairProgramHead arity p) ⊔
        app (app semiCandidate (erase arity (Algebra.denote p.term))) ⊥ := by
  classical
  by_cases hv : Valid arity (Algebra.denote p.term)
  · have hb := p.answerBound arity hv
    obtain ⟨i, hi⟩ := p.isHandler arity hb
    have hl := p.argumentCount arity i hi hb
    have he : app cast.raw (Algebra.denote p.term) = Algebra.denote (repairProgramHead arity p) := by
      apply le_antisymm ?_ (p.round_lower cast i hi hl)
      apply (cast.le_iff _ _).mpr
      intro r s hadm
      apply le_of_applyList_fin m
      intro env
      rw [cast.transport_apply]
      exact (app_mono le_rfl (p.round_upper arity i hi hb s env)).trans
        ((Algebra.admissible_iff r s).mp hadm _)
    rw [← he]
    exact cast.sup_erasure_obligation _
  · rw [cast.rejects_invalid _ hv, semiCandidate_raise
      (fun h => hv ((valid_iff_erase_le_identity arity _).mpr h)), top_apply, sup_top_eq]

section

local notation "TOP" => Top.top

/-- A unary handler applied to a payload and the unchanged answer arguments. -/
def ProgramHead.unary {m k : Nat} (i : Fin m)
    (payload : HeadExpr (Fin (m + k))) : ProgramHead m k :=
  ⟨old k i, payload :: (List.ofFn fun j => .var (bound m k j)).reverse⟩

theorem ProgramHead.unary_apply {m k : Nat} (i : Fin m)
    (payload : HeadExpr (Fin (m + k))) (env : Fin m → Behavior) (zs : Fin k → Behavior) :
    applyList (applyList (Algebra.denote (ProgramHead.unary i payload).term)
      (List.ofFn env).reverse) (List.ofFn zs).reverse =
      applyList (app (env i) (payload.eval (extend env zs))) (List.ofFn zs).reverse := by
  rw [ProgramHead.apply]
  simp only [ProgramHead.unary, ReadbackScope.extend_old, List.map_cons, List.map_reverse,
    List.map_ofFn, Function.comp_def, HeadExpr.eval, ReadbackScope.extend_bound, applyList]

/-- A unary constructor head with unchanged forwarding erases to identity.
The cast substitutes TOP inside the payload and keeps the selected tag. -/
theorem Cast.round_unaryProgramHead {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (i : Fin m) (hi : arity i = 1) (payload : HeadExpr (Fin (m + k)))
    (env : Fin m → Behavior) :
    applyList (app cast.raw (Algebra.denote (ProgramHead.unary i payload).term))
      (List.ofFn env).reverse = app (env i) (payload.eval (fun _ => TOP)) := by
  let p := ProgramHead.unary i payload
  have he : erase arity (Algebra.denote p.term) = Algebra.denote .identity := by
    apply Behavior.ext
    intro z
    rw [erase_apply, Behavior.identity_apply]
    apply eq_of_applyList_fin k
    intro zs
    rw [ProgramHead.unary_apply, hi]
    rw [show constant 1 z = app (Algebra.denote .k) z from rfl, k_apply]
  have h := cast.repairProgramHead_spec p
  rw [he, semiCandidate_identity, Behavior.identity_apply, sup_bot_eq] at h
  rw [h, repairProgramHead_handler arity p i rfl, Algebra.denote.eq_4, denote_top]
  change applyList (app (Algebra.denote (programPayloadTerm arity i (p.args.take (arity i)))) TOP)
    (List.ofFn env).reverse = _
  rw [programPayloadTerm_top]
  change applyList (env i) (((payload :: _).take (arity i)).map _) = _
  rw [hi]
  rfl

end

/-- Add eta arguments to a head normal form without evaluating its
existing payload programs. -/
def HeadProgram.eta {n : Nat} (p : HeadProgram n) (k : Nat) : ProgramHead n k :=
  ⟨old k p.head,
    (p.args.map (fun t => t.rename (old k))) ++ (List.ofFn (fun j => .var (bound n k j))).reverse⟩

theorem HeadProgram.eta_denote {n : Nat} (p : HeadProgram n) (k : Nat) :
    (Algebra.denote (p.eta k).term : Behavior) = Algebra.denote p.term := by
  apply eq_of_applyList_fin n
  intro env
  apply eq_of_applyList_fin k
  intro zs
  rw [ProgramHead.apply, p.apply]
  simp only [HeadProgram.eta, ReadbackScope.extend_old, List.map_append, List.map_map,
    Function.comp_def, HeadExpr.eval_rename, HeadExpr.eval, ReadbackScope.extend_bound,
    List.map_reverse, List.map_ofFn, applyList_append]

/-- Prepare any closed head normal form for a signature with m handlers.
Only a short lambda prefix needs eta expansion. -/
def HeadProgram.forSignature {n : Nat} (p : HeadProgram n) (m : Nat) : ProgramHead m (n - m) :=
  cast (congrArg HeadProgram (show n + (m - n) = m + (n - m) by omega)) (p.eta (m - n))

private theorem HeadProgram.term_cast {n m : Nat} (h : n = m) (p : HeadProgram n) :
    (cast (congrArg HeadProgram h) p).term = p.term := by
  cases h
  rfl

theorem HeadProgram.forSignature_denote {n : Nat} (p : HeadProgram n) (m : Nat) :
    (Algebra.denote (p.forSignature m).term : Behavior) = Algebra.denote p.term := by
  unfold HeadProgram.forSignature
  have h : n + (m - n) = m + (n - m) := by omega
  exact (congrArg (fun t : Term => (Algebra.denote t : Behavior))
    (HeadProgram.term_cast h (p.eta (m - n)))).trans (p.eta_denote _)

/-- The repaired-candidate equation for an arbitrary closed head normal
form, with finite SKJ repair and arbitrary programs in the payload slots. -/
theorem Cast.repairHead_spec {m n : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (p : HeadProgram n) :
    app cast.raw (Algebra.denote p.term) =
      Algebra.denote (repairProgramHead arity (p.forSignature m)) ⊔
        app (app rawSemi (erase arity (Algebra.denote p.term))) ⊥ := by
  have h := cast.repairProgramHead_spec (p.forSignature m)
  rw [p.forSignature_denote] at h
  rw [rawSemi_eq_semiCandidate]
  exact h

end Hstar.Polynomial
