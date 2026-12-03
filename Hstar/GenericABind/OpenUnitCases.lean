module

public import Hstar.GenericABind.OpenUnitSteps
import Hstar.GenericABind.Relabel
import Mathlib.Data.List.Forall2
import Hstar.GenericABind.Projection
import Hstar.GenericABind.Reducer

/-! Case lemmas for the open unit law: ordinary steps, binders and the
two marked steps. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

/-- Generalization of `stepGoal` to a later fresh-name supply. -/
theorem stepGoal' {a next next₂ last : Nat} {h : Head} {t t₂ : Expr 0} {xs xs₂ : List (Expr 0)}
    (hle : next ≤ next₂)
    (hrule : TopGoal next₂ t₂ xs₂ → TopGoal next t xs)
    (hsem : ∀ atoms : Atom → Behavior, (∀ c, Algebra.Admissible (atoms (.retract c)) (atoms (.sec c))) →
      (xs₂.foldl Expr.app t₂).denote atoms Fin.elim0 ≤ (xs.foldl Expr.app t).denote atoms Fin.elim0)
    (ih : TopGoal next₂ t₂ xs₂ ∧ InspGoal a next₂ last h t₂ xs₂) :
    TopGoal next t xs ∧ InspGoal a next last h t xs := by
  refine ⟨hrule ih.1, ?_⟩
  obtain ⟨h', hm, hbare, hl⟩ := ih.2
  refine ⟨h', hm, hbare, ?_⟩
  intro m k outer b args σ hσ
  exact (hl outer b args σ (hσ.lower hle le_rfl)).trans
    ((Frame.insp outer b k args).less_fill (readRigids_le σ hsem))

/-! ### The identity reading of rigid names -/

def readId (i : Nat) : Expr 0 := .atom (.rigid i)

theorem Expr.replaceRigids_readId {n : Nat} (u : Expr n) :
    u.replaceRigids (fun i => .atom (.rigid i)) = u := by
  induction u with
  | var | code => rfl
  | atom x => cases x <;> rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.replaceRigids, hf, hx]
  | lam _ ih => simp only [Expr.replaceRigids, Expr.rename]; exact congrArg _ ih
  | bind _ ih => simp only [Expr.replaceRigids, Expr.rename]; exact congrArg _ ih

theorem Expr.readRigids_readId (t : Expr 0) : t.readRigids readId = t := by
  rw [Expr.readRigids, Expr.rename_closed_zero]
  exact Expr.replaceRigids_readId t

theorem readId_ok (next last : Nat) : ReadOK readId next last := by
  refine ⟨fun i => Or.inr (Or.inl ⟨i, rfl⟩), ?_, fun i _ => rfl⟩
  intro i c hc
  simp [readId, Expr.testSection] at hc

/-! ### Top-level convergence from a contextual TOP -/

theorem topGoal_of_less_top {next : Nat} {t : Expr 0} {xs : List (Expr 0)}
    (hlive : LiveAt next (xs.foldl Expr.app t))
    (h : Less (.code .top) (xs.foldl Expr.app t)) : TopGoal next t xs := by
  have htop : Observes (.code .top) := ⟨_, _, .top⟩
  obtain ⟨last, head, run⟩ := converges_rebase (LiveAt.of_bound le_rfl) hlive (h.observes htop)
  refine ⟨last, head, ?_⟩
  have := (exposes_foldl_app t xs [] head).mp run
  simpa using this

theorem topGoal_of_observes {next : Nat} {t : Expr 0} {xs : List (Expr 0)}
    (hlive : LiveAt next (xs.foldl Expr.app t))
    (h : Observes (xs.foldl Expr.app t)) : TopGoal next t xs := by
  obtain ⟨last, head, run⟩ := converges_rebase (LiveAt.of_bound le_rfl) hlive h
  refine ⟨last, head, ?_⟩
  have := (exposes_foldl_app t xs [] head).mp run
  simpa using this

theorem observes_of_topGoal {next : Nat} {t : Expr 0} {xs : List (Expr 0)}
    (hlive : LiveAt next (xs.foldl Expr.app t)) (h : TopGoal next t xs) :
    Observes (xs.foldl Expr.app t) := by
  obtain ⟨last, head, run⟩ := h
  apply converges_rebase hlive (LiveAt.of_bound le_rfl)
  refine ⟨last, head, ?_⟩
  exact (exposes_foldl_app t xs [] head).mpr (by simpa using run)

theorem LiveStack.foldl' {next : Nat} {f : Expr 0} {xs : List (Expr 0)} (hf : LiveAt next f)
    (hx : LiveStack next xs) : LiveAt next (xs.foldl Expr.app f) := LiveStack.foldl hf hx

/-! ### Ordinary cases -/

theorem case_top (a next : Nat) (args : List (Expr 0)) :
    ExposesMotive a next (.code .top) args next .top := by
  intro t' xs' ht hxs _ _ _
  rw [ht.code_inv]
  refine ⟨⟨next, .top, .top⟩, .top, MarkedHead.refl a _, (fun c hc => by cases hc), ?_⟩
  intro m k outer b args σ _
  apply (Frame.insp outer b k args).less_fill
  apply readRigids_le σ
  intro atoms _
  rw [Expr.denote_foldl_app]
  simp only [Head.top, Head.term, List.foldl_nil, Option.elim, Expr.denote_code]
  change (Top.top : Behavior) ≤ applyList Top.top _
  rw [applyList_top]

theorem case_atom (a next : Nat) (x : Atom) (args : List (Expr 0))
    (hbare : ∀ i, x = .retract i → args = []) :
    ExposesMotive a next (.atom x) args next ⟨[], some x, args⟩ := by
  intro t' xs' ht hxs _ _ _
  rw [ht.atom_inv]
  refine ⟨⟨next, _, .atom (fun i hi => ?_)⟩, ⟨[], some x, xs'⟩, ⟨rfl, rfl, hxs⟩, ?_, ?_⟩
  · have := hbare i hi
    subst this
    cases hxs
    rfl
  · intro c hc
    have := hbare c (Option.some.inj hc)
    subst this
    cases hxs
    rfl
  · intro m k outer b args σ _
    exact Less.refl _

theorem case_app {a next last : Nat} {f x : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next f (x :: args) last h) :
    ExposesMotive a next (.app f x) args last h := by
  intro t' xs' ht hxs hlt hls ha
  obtain ⟨f', x', rfl, hf, hx⟩ := ht.app_inv
  cases hlt with
  | app hlf hlx =>
    exact stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .app r⟩) (fun _ _ => le_rfl)
      (ih f' (x' :: xs') hf (.cons hx hxs) hlf (.cons hlx hls) ha)

theorem case_codeApp {a next last : Nat} {f x : Observation.Code} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next (.code f) (.code x :: args) last h) :
    ExposesMotive a next (.code (.app f x)) args last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .codeApp r⟩) ?_
    (ih (.code f) (.code x :: xs') (.code f) (.cons (.code x) hxs) (.code _) (.cons (.code _) hls) ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  exact le_rfl

theorem case_s {a next last : Nat} {f g x : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next (.app (.app f x) (.app g x)) args last h) :
    ExposesMotive a next (.code .s) (f :: g :: x :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hf, _ | ⟨hg, _ | ⟨hx, hxs⟩⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .s r⟩) ?_
    (ih _ _ (.app (.app hf hx) (.app hg hx)) hxs
      (.app (.app hls.head hls.tail.tail.head) (.app hls.tail.head hls.tail.tail.head)) hls.tail.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [show ∀ f g x : Behavior, Behavior.app (Behavior.app (Behavior.app (ofCode .s) f) g) x =
    Behavior.app (Behavior.app f x) (Behavior.app g x) from Algebra.s_apply]

theorem case_k {a next last : Nat} {x y : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next x args last h) :
    ExposesMotive a next (.code .k) (x :: y :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hx, _ | ⟨hy, hxs⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .k r⟩) ?_ (ih _ _ hx hxs hls.head hls.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .k) x) y = x from Behavior.k_apply]

theorem case_i {a next last : Nat} {x : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next x args last h) :
    ExposesMotive a next (.code .ident) (x :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hx, hxs⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .i r⟩) ?_ (ih _ _ hx hxs hls.head hls.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [primitive_i_eq, Behavior.identity_apply]

theorem case_b {a next last : Nat} {f g x : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next (.app f (.app g x)) args last h) :
    ExposesMotive a next (.code .compose) (f :: g :: x :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hf, _ | ⟨hg, _ | ⟨hx, hxs⟩⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .b r⟩) ?_
    (ih _ _ (.app hf (.app hg hx)) hxs
      (.app hls.head (.app hls.tail.head hls.tail.tail.head)) hls.tail.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [primitive_b_eq, show ∀ f g x : Behavior,
    Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) f) g) x = Behavior.app f (Behavior.app g x)
    from Algebra.b_apply]

theorem case_w {a next last : Nat} {f x : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next (.app (.app f x) x) args last h) :
    ExposesMotive a next (.code .copy) (f :: x :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hf, _ | ⟨hx, hxs⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .w r⟩) ?_
    (ih _ _ (.app (.app hf hx) hx) hxs (.app (.app hls.head hls.tail.head) hls.tail.head) hls.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [primitive_w_eq, show ∀ f x : Behavior,
    Behavior.app (Behavior.app (Algebra.denote .w) f) x = Behavior.app (Behavior.app f x) x from Algebra.w_apply]

theorem case_jLeft {a next last : Nat} {x y : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next x args last h) :
    ExposesMotive a next (.code .j) (x :: y :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hx, _ | ⟨hy, hxs⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .jLeft r⟩) ?_ (ih _ _ hx hxs hls.head hls.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .j) x) y = x ⊔ y from Behavior.j_apply]
  exact applyList_mono le_sup_left _

theorem case_jRight {a next last : Nat} {x y : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next y args last h) :
    ExposesMotive a next (.code .j) (x :: y :: args) last h := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  rcases hxs with _ | ⟨hx, _ | ⟨hy, hxs⟩⟩
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .jRight r⟩) ?_
    (ih _ _ hy hxs hls.tail.head hls.tail.tail ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_app, Expr.denote_code]
  rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (ofCode .j) x) y = x ⊔ y from Behavior.j_apply]
  exact applyList_mono le_sup_right _

theorem case_joinLeft {a next last : Nat} {x y : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next x args last h) :
    ExposesMotive a next (.join x y) args last h := by
  intro t' xs' ht hxs hlt hls ha
  obtain ⟨x', y', rfl, hx, _⟩ := ht.join_inv
  cases hlt with
  | join hlx _ =>
    refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .joinLeft r⟩) ?_ (ih _ _ hx hxs hlx hls ha)
    intro atoms _
    rw [Expr.denote_foldl_app, Expr.denote_foldl_app, Expr.denote_join]
    exact applyList_mono le_sup_left _

theorem case_joinRight {a next last : Nat} {x y : Expr 0} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a next y args last h) :
    ExposesMotive a next (.join x y) args last h := by
  intro t' xs' ht hxs hlt hls ha
  obtain ⟨x', y', rfl, _, hy⟩ := ht.join_inv
  cases hlt with
  | join _ hly =>
    refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .joinRight r⟩) ?_ (ih _ _ hy hxs hly hls ha)
    intro atoms _
    rw [Expr.denote_foldl_app, Expr.denote_foldl_app, Expr.denote_join]
    exact applyList_mono le_sup_right _

theorem case_bind {a next last : Nat} {b : Expr 2} {args : List (Expr 0)} {h : Head}
    (ih : ExposesMotive a (next + 1) (b.openPair next) args last h) :
    ExposesMotive a next (.bind b) args last h := by
  intro t' xs' ht hxs hlt hls ha
  obtain ⟨b', rfl, hb⟩ := ht.bind_inv
  cases hlt with
  | bind hlb =>
    refine stepGoal' (Nat.le_succ next) (fun ⟨l, h, r⟩ => ⟨l, h, .bind r⟩) ?_
      (ih _ _ (hb.openPair next) hxs hlb.openPair (hls.weaken (Nat.le_succ next)) (by omega))
    intro atoms hadm
    rw [Expr.denote_foldl_app, Expr.denote_foldl_app]
    exact applyList_mono (b'.denote_openPair_le next atoms (hadm next)) _

theorem case_beta_plain {a next last : Nat} {body body' : Expr 1} {x x' : Expr 0} {args args' : List (Expr 0)}
    {h : Head} (hb : Marked a body body') (hx : Marked a x x') (hxs : MarkedStack a args args')
    (hlb : LiveAt next body) (hlx : LiveAt next x) (hls : LiveStack next args) (ha : a < next)
    (ih : ExposesMotive a next (body.beta x) args last h) :
    TopGoal next (.lam body') (x' :: args') ∧ InspGoal a next last h (.lam body') (x' :: args') := by
  refine stepGoal' le_rfl (fun ⟨l, h, r⟩ => ⟨l, h, .beta r⟩) ?_
    (ih _ _ (hb.beta hx) hxs (hlb.beta hlx) hls ha)
  intro atoms _
  simp only [List.foldl_cons, Expr.denote_foldl_app, Expr.denote_beta, Expr.denote_app]
  exact le_rfl

/-! ### Binder cases -/

theorem case_etaCode {a next last : Nat} {c : Observation.Code} {args : List (Expr 0)} {h : Head}
    (short : args.length < arity c)
    (ih : ExposesMotive a (next + 1) (.code c) (args ++ [.atom (.rigid next)]) last h) :
    ExposesMotive a next (.code c) args last (h.withBinder next) := by
  intro t' xs' ht hxs _ hls ha
  rw [ht.code_inv]
  have hxs' : MarkedStack a (args ++ [.atom (.rigid next)]) (xs' ++ [.atom (.rigid next)]) :=
    List.rel_append hxs (.cons (.atom _) .nil)
  have hls' : LiveStack (next + 1) (args ++ [.atom (.rigid next)]) :=
    (hls.weaken (Nat.le_succ next)).append (.cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _))
  obtain ⟨htop, h', hm, hbare, hl⟩ := ih _ _ (.code c) hxs' (.code c) hls' (by omega)
  refine ⟨?_, h'.withBinder next, ⟨by simp [Head.withBinder, hm.binders], hm.atom, hm.args⟩, hbare, ?_⟩
  · obtain ⟨l, h₁, r⟩ := htop
    exact ⟨l, _, .etaCode (by rw [← hxs.length_eq]; exact short) r⟩
  · intro m k outer b fargs σ hσ
    have hlive : LiveAt next (xs'.foldl Expr.app (.code c)) :=
      LiveStack.foldl (.code c) (hxs.live hls ha)
    have h₁ := hl outer b fargs (k := k + 1) (pushRigid σ next) hσ.push
    rw [List.foldl_append] at h₁
    exact h₁.trans ((Frame.insp outer b k fargs).less_fill (readRigids_eta σ hlive))

theorem case_lambda_plain {a next last : Nat} {body body' : Expr 1} {h : Head} (hb : Marked a body body')
    (hlb : LiveAt next body) (ha : a < next)
    (ih : ExposesMotive a (next + 1) (body.beta (.atom (.rigid next))) [] last h) :
    TopGoal next (.lam body') [] ∧ InspGoal a next last (h.withBinder next) (.lam body') [] := by
  have hl₁ := (hlb.weaken (Nat.le_succ next)).beta (.atom (.rigid next) (Nat.lt_succ_self _))
  obtain ⟨htop, h', hm, hbare, hl⟩ := ih _ [] (hb.beta (.atom _)) .nil hl₁ (.nil _) (by omega)
  refine ⟨?_, h'.withBinder next, ⟨by simp [Head.withBinder, hm.binders], hm.atom, hm.args⟩, hbare, ?_⟩
  · obtain ⟨l, h₁, r⟩ := htop
    exact ⟨l, _, .lambda r⟩
  · intro m k outer b fargs σ hσ
    have h₁ := hl outer b fargs (k := k + 1) (pushRigid σ next) hσ.push
    exact h₁.trans ((Frame.insp outer b k fargs).less_fill (readRigids_lambda σ (hb.live hlb ha)))

/-! ### Marked steps -/

private def unitBody (a : Nat) {n : Nat} : Expr (n + 1) :=
  .app (.atom (.sec a)) (.app (.atom (.retract a)) (.var 0))

theorem unitAt_readRigids (a : Nat) {n : Nat} (σ : Nat → Expr n) :
    (unitAt a : Expr 0).readRigids σ = unitAt a := rfl

/-- Replacing a marked identity by the unit function inside an inspection
frame increases the readback. -/
theorem frame_wrap_unit (a : Nat) {m k : Nat} (outer : Frame m) (b : Nat) (args : List (Expr m))
    (x : Expr (m + k)) (fields : List (Expr (m + k))) :
    Less ((Frame.insp outer b k args).fill (fields.foldl Expr.app x))
      ((Frame.insp outer b k args).fill (fields.foldl Expr.app ((unitAt a).app x))) := by
  apply Less.trans (y := (Frame.insp outer b k args).fill
    (fields.foldl Expr.app ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app x))))
  · exact (outer.less_fill ((contextual_retract_wrap_spine a b x fields).foldl_app args))
  · apply (Frame.insp outer b k args).less_fill
    apply Less.foldl_app
    exact (contextual_beta (unitBody a) x).2

theorem case_beta_unit {a next last : Nat} {x x' : Expr 0} {args args' : List (Expr 0)} {h : Head}
    (hx : Marked a x x') (hxs : MarkedStack a args args')
    (hlx : LiveAt next x) (hls : LiveStack next args) (ha : a < next)
    (ih : ExposesMotive a next x args last h) :
    TopGoal next (unitAt a) (x' :: args') ∧ InspGoal a next last h (unitAt a) (x' :: args') := by
  obtain ⟨_, h', hm, hbare, hl⟩ := ih x' args' hx hxs hlx hls ha
  refine ⟨⟨next, _, .beta (.app (.atom (fun _ he => by cases he)))⟩, h', hm, hbare, ?_⟩
  intro m k outer b fargs σ hσ
  refine (hl outer b fargs σ hσ).trans ?_
  simp only [List.foldl_cons, readRigids_foldl]
  exact frame_wrap_unit a outer b fargs _ _

theorem case_lambda_unit {a next last : Nat} {h : Head}
    (hh : h = ⟨[], some (.rigid next), []⟩) :
    TopGoal next (unitAt a) [] ∧ InspGoal a next last (h.withBinder next) (unitAt a) [] := by
  subst hh
  refine ⟨⟨next + 1, _, .lambda (.app (.atom (fun _ he => by cases he)))⟩, _, MarkedHead.refl a _,
    (fun c hc => by cases hc), ?_⟩
  intro m k outer b fargs σ _
  have hrb : (Head.withBinder ⟨[], some (.rigid next), []⟩ next).readback σ = Expr.lam (.var 0) := by
    simp [Head.withBinder, Head.readback, readLambdas, Head.term, Expr.readRigids, Expr.rename,
      Expr.replaceRigids, pushRigid]
  rw [hrb, List.foldl_nil, unitAt_readRigids]
  exact outer.less_fill ((contextual_retract_wrap_spine a b (k := k + 1) (.var 0) []).foldl_app fargs)

end Hstar.GenericABind
