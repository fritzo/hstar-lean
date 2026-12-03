module

public import Hstar.GenericABind.Reducer
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.UnitContext
import Hstar.GenericABind.OpenUnit
import Hstar.GenericABind.Approximation
import Hstar.Bohm.Cover

/-! A nominal trace is a closed SKJ test with a stack supplying the live
names and the subject. The same live assignment is used on the entire stack.
The test itself needs no extended syntax or access to the subject's binders. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

structure NominalTrace where
  test : Term
  names : List Atom

def NominalTrace.run {n : Nat} (trace : NominalTrace) (t : Expr n) : Expr 0 :=
  (trace.names.map Expr.atom ++ [t.closeLambdas]).foldl Expr.app (.code (.ofTerm trace.test))

def NominalTraceLess {n : Nat} (t u : Expr n) : Prop :=
  ∀ trace : NominalTrace, Observes (trace.run t) → Observes (trace.run u)

private def subjectCall (n : Nat) : Expr (n + 1) :=
  (List.ofFn (fun i : Fin n => Expr.var i.castSucc)).reverse.foldl Expr.app (.var (Fin.last n))

private theorem Context.denote_subject {n : Nat} (c : Context n 0) (t : Expr n)
    (atoms : Atom → Behavior) :
    app ((c.withArgument (subjectCall n)).lam.evalClosed atoms) (t.closeLambdas.evalClosed atoms) =
      (c.fill t).evalClosed atoms := by
  simp only [Expr.evalClosed, Expr.denote_lam_apply]
  have he (f : Behavior) : Fin.cases (motive := fun _ => Behavior) f Fin.elim0 = Fin.snoc Fin.elim0 f := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    change f = Fin.snoc (α := fun _ => Behavior) Fin.elim0 f (Fin.last 0)
    rw [Fin.snoc_last]
  rw [he]
  apply c.denote_withArgument
  intro env
  simp only [subjectCall, Expr.denote_foldl_app, Expr.denote_var, Fin.snoc_last, Fin.snoc_castSucc,
    List.map_reverse, List.map_ofFn, Function.comp_def, Expr.denote_closeLambdas]

private def stackAbstract : {n : Nat} → Hstar.Expr (Fin n) → Term
  | 0, e => (e.rename (Fin.elim0 : Fin 0 → Empty)).close
  | _ + 1, e => stackAbstract (e.rename (Fin.cases none some)).abstract

private theorem stackAbstract_apply {n : Nat} (e : Hstar.Expr (Fin n)) (env : Fin n → Behavior) :
    applyList (Algebra.denote (stackAbstract e)) (List.ofFn env).reverse = Algebra.eval env e := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.reverse_nil, applyList, stackAbstract, Algebra.denote_close, Algebra.eval_rename]
    congr 1
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, applyList_append, stackAbstract, ih, applyList, applyList]
    change Algebra.app (Algebra.eval _ _) _ = _
    rw [Algebra.abstract_apply, Algebra.eval_rename]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private def substituteCore {α β : Type} (σ : α → Hstar.Expr β) : Hstar.Expr α → Hstar.Expr β
  | .var a => σ a
  | .const c => .const c
  | .app f x => .app (substituteCore σ f) (substituteCore σ x)

private theorem eval_substituteCore {α β : Type} (σ : α → Hstar.Expr β) (env : β → Behavior)
    (e : Hstar.Expr α) :
    Algebra.eval env (substituteCore σ e) = Algebra.eval (fun a => Algebra.eval env (σ a)) e := by
  induction e <;> simp [substituteCore, Algebra.eval, *]

private def coreNames {α : Type} (name : α → Option Atom) : Hstar.Expr α → List Atom
  | .var a => (name a).toList
  | .const _ => []
  | .app f x => coreNames name f ++ coreNames name x

private theorem coreEval_congr {α : Type} (name : α → Option Atom) (e : Hstar.Expr α)
    (v w : α → Behavior)
    (h : ∀ a, (∀ b, name a = some b → b ∈ coreNames name e) → v a = w a) :
    Algebra.eval v e = Algebra.eval w e := by
  induction e with
  | var a => exact h a (fun b he => by simp [coreNames, he])
  | const => rfl
  | app f x hf hx =>
    rw [Algebra.eval, Algebra.eval, hf, hx]
    · intro a ha
      exact h a (fun b hb => List.mem_append_right _ (ha b hb))
    · intro a ha
      exact h a (fun b hb => List.mem_append_left _ (ha b hb))

private theorem Context.exists_nominalTrace {n : Nat} (c : Context n 0) :
    ∃ trace : NominalTrace, ∀ t : Expr n, ∀ atoms,
      (trace.run t).evalClosed atoms = (c.fill t).evalClosed atoms := by
  let source := c.withArgument (subjectCall n)
  let name : (Atom ⊕ Unit) ⊕ Fin 1 → Option Atom := Sum.elim (Sum.elim some (fun _ => none)) (fun _ => none)
  let names := coreNames name source.choiceCore
  let codeAtom (a : Atom) : Hstar.Expr (Fin (names.length + 1)) :=
    if ha : a ∈ names then .var (Fin.succ ⟨names.idxOf a, List.idxOf_lt_length_iff.mpr ha⟩)
    else .const .bottom
  let σ : (Atom ⊕ Unit) ⊕ Fin 1 → Hstar.Expr (Fin (names.length + 1)) :=
    Sum.elim (Sum.elim codeAtom (fun _ => .const .aConstructor)) (fun _ => .var 0)
  refine ⟨⟨stackAbstract (substituteCore σ source.choiceCore), names.reverse⟩, ?_⟩
  intro t atoms
  let subject := t.closeLambdas.evalClosed atoms
  let env := Fin.cases (motive := fun _ => Behavior) subject (fun i : Fin names.length => atoms names[i.val])
  have hstack :
      ((names.reverse.map Expr.atom ++ [t.closeLambdas]).map (Expr.evalClosed atoms)) =
        (List.ofFn env).reverse := by
    simp only [List.ofFn_succ, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.map_reverse, List.map_map, Expr.evalClosed, Expr.denote_atom, Function.comp_def,
      env, Fin.cases_zero, Fin.cases_succ, subject]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [NominalTrace.run, Expr.evalClosed, Expr.denote_foldl_app, Expr.denote_code, ← Behavior.denote_eq]
  change applyList (Algebra.denote (stackAbstract (substituteCore σ source.choiceCore)))
    ((names.reverse.map Expr.atom ++ [t.closeLambdas]).map (Expr.evalClosed atoms)) = _
  rw [hstack, stackAbstract_apply, eval_substituteCore, ← c.denote_subject t atoms,
    Expr.evalClosed, Expr.denote_lam_apply]
  change _ = Algebra.eval (Sum.elim (Sum.elim atoms (fun _ => aConstructor)) (Fin.cases subject Fin.elim0))
    source.choiceCore
  apply coreEval_congr name
  intro a ha
  rcases a with (a | _) | i
  · have hm : a ∈ names := ha a rfl
    simp only [σ, Sum.elim_inl, codeAtom, dite_eq_left hm, Algebra.eval, env, Fin.cases_succ,
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)]
  · exact rfl
  · exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- Contextual comparison is inclusion of finite nominal observations,
at every de Bruijn depth and with arbitrary named atoms in the test. -/
theorem less_iff_nominalTraceLess {n : Nat} {t u : Expr n} :
    Less t u ↔ NominalTraceLess t u := by
  constructor
  · intro h trace
    simp only [NominalTrace.run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ((Less.refl _).app h.closeLambdas).observes
  · intro h c ht
    obtain ⟨trace, he⟩ := c.exists_nominalTrace
    have compare (x : Expr n) :
        Less (trace.run x) (c.fill x) ∧ Less (c.fill x) (trace.run x) := by
      apply contextual_eq_of_denote assigned_dominance
      intro atoms env
      have eq : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
      exact eq ▸ he x atoms
    exact (compare u).1.observes (h trace ((compare t).2.observes ht))

private theorem observes_iff_admissible {t : Expr 0} :
    Observes t ↔ ∃ atoms : Atom → Behavior,
      (∀ a, Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) ∧
        t.evalClosed atoms ≠ ⊥ := by
  constructor
  · rintro ⟨last, head, run⟩
    obtain ⟨budget, tests, safe, success⟩ := run.realized
      (fun _ _ h => pair_le_aConstructor h) (LiveAt.of_bound le_rfl) (.nil _)
    exact ⟨atomValue budget (tests.realize budget) (fun _ => false),
      fun a => (tests.realize_exact safe a).le, success⟩
  · rintro ⟨atoms, hadm, h⟩
    exact concrete_to_generic_of_assigned_dominance assigned_dominance
      (LiveAt.of_bound le_rfl) atoms (fun a _ => hadm a) h

private def updatePair (atoms : Atom → Behavior) (a : Nat) (r s : Behavior) (name : Atom) : Behavior :=
  if name = .retract a then r else if name = .sec a then s else atoms name

private theorem admissible_updatePair (atoms : Atom → Behavior) (a : Nat) (r s : Behavior)
    (h : ∀ b, Algebra.Admissible (atoms (.retract b)) (atoms (.sec b)))
    (hadm : Algebra.Admissible r s) :
    ∀ b, Algebra.Admissible (updatePair atoms a r s (.retract b)) (updatePair atoms a r s (.sec b)) := by
  intro b
  by_cases hb : b = a
  · subst b
    simpa [updatePair] using hadm
  · simpa [updatePair, hb] using h b

private theorem eval_id (atoms : Atom → Behavior) :
    (Expr.lam (.var 0)).denote atoms Fin.elim0 = Algebra.denote .identity := by
  apply Behavior.ext
  intro x
  rw [Expr.denote_lam_apply, Expr.denote_var, Fin.cases_zero, Behavior.identity_apply]

private theorem eval_unit (a : Nat) (atoms : Atom → Behavior) :
    (unitFunction a).denote atoms Fin.elim0 = Algebra.comp (atoms (.sec a)) (atoms (.retract a)) := by
  apply Behavior.ext
  intro x
  rw [Behavior.comp_apply]
  simp only [unitFunction, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_atom,
    Expr.denote_var, Fin.cases_zero]

/-- All other names in a nominal observation can be held fixed while the
observer receives a replacement pair and a test subject. -/
private theorem NominalTrace.exists_pairObserver (trace : NominalTrace) (a : Nat)
    (atoms : Atom → Behavior) :
    ∃ f : Behavior, ∀ r s x, app (app (app f r) s) x =
      app (applyList (Algebra.denote trace.test) (trace.names.map (updatePair atoms a r s))) x := by
  classical
  have repr (name : Atom) : ∃ c : Code, ofCode c = atoms name :=
    Quotient.inductionOn (atoms name) (fun c => ⟨c, rfl⟩)
  choose code hcode using repr
  let arg (name : Atom) : Expr 3 :=
    if name = .retract a then .var 2 else if name = .sec a then .var 1 else .code (code name)
  let body := ((trace.names.map arg).foldl Expr.app (.code (.ofTerm trace.test))).app (.var 0)
  refine ⟨body.lam.lam.lam.evalClosed atoms, ?_⟩
  intro r s x
  simp only [body, Expr.evalClosed, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_foldl_app,
    Expr.denote_var, Fin.cases_zero, Expr.denote_code, ← Behavior.denote_eq, List.map_map]
  congr 3
  funext name
  change (arg name).denote atoms (Fin.cases x (Fin.cases s (Fin.cases r Fin.elim0))) =
    updatePair atoms a r s name
  by_cases hr : name = .retract a
  · simp only [arg, updatePair, hr, ite_true, Expr.denote_var]
    rfl
  by_cases hs : name = .sec a
  · simp only [arg, updatePair, hs, ite_true]
    rfl
  · simp only [arg, updatePair, hr, hs, ite_false, Expr.denote_code, hcode]

/-- The open unit is equivalent to a closed observation problem over
one shared admissible pair. The observer may use both coordinates and
may apply or copy the third argument. -/
theorem contextual_open_unit_iff_pair_observations (a : Nat) :
    Less (n := 1) (.var 0) ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app (.var 0))) ↔
      ∀ f : Behavior,
        (∃ r s : Behavior, Algebra.Admissible r s ∧
          app (app (app f r) s) (Algebra.denote .identity) ≠ ⊥) →
        ∃ r s : Behavior, Algebra.Admissible r s ∧
          app (app (app f r) s) (Algebra.comp s r) ≠ ⊥ := by
  rw [contextual_open_unit_iff]
  constructor
  · intro h f source
    obtain ⟨r, s, hadm, hpos⟩ := source
    obtain ⟨code, rfl⟩ : ∃ code : Code, ofCode code = f :=
      Quotient.inductionOn f (fun c => ⟨c, rfl⟩)
    let observer : Expr 0 := ((.code code : Expr 0).app (.atom (.retract a))).app (.atom (.sec a))
    have hworld : ∀ b, Algebra.Admissible (updatePair (fun _ => ⊥) a r s (.retract b))
        (updatePair (fun _ => ⊥) a r s (.sec b)) := by
      apply admissible_updatePair _ _ _ _ _ hadm
      intro b
      apply (Algebra.admissible_iff _ _).mpr
      intro x
      change app ⊥ (app ⊥ x) ≤ x
      rw [bot_apply]
      exact _root_.bot_le
    have obs : Observes (observer.app (.lam (.var 0))) := by
      apply observes_iff_admissible.mpr
      refine ⟨updatePair (fun _ => ⊥) a r s, hworld, ?_⟩
      simpa only [Expr.evalClosed, Expr.denote_app, eval_id, observer,
        Expr.denote_atom, Expr.denote_code, updatePair, reduceCtorEq, ite_true, ite_false] using hpos
    obtain ⟨atoms, ha, success⟩ := observes_iff_admissible.mp (((Less.refl observer).app h).observes obs)
    refine ⟨atoms (.retract a), atoms (.sec a), ha a, ?_⟩
    simpa only [Expr.evalClosed, Expr.denote_app, eval_unit, observer,
      Expr.denote_atom, Expr.denote_code] using success
  · intro h c obs
    obtain ⟨trace, he⟩ := c.exists_nominalTrace
    obtain ⟨atoms, ha, hsource⟩ := observes_iff_admissible.mp obs
    obtain ⟨f, hf⟩ := trace.exists_pairObserver a atoms
    have ht (r s : Behavior) (t : Expr 0) :
        app (app (app f r) s) (t.evalClosed (updatePair atoms a r s)) =
          (c.fill t).evalClosed (updatePair atoms a r s) := by
      rw [hf, ← he]
      simp only [NominalTrace.run, Expr.evalClosed, Expr.denote_foldl_app, Expr.denote_code,
        List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, Expr.denote_atom,
        Expr.closeLambdas, applyList_append, applyList, ← Behavior.denote_eq]
    have hui : updatePair atoms a (atoms (.retract a)) (atoms (.sec a)) = atoms := by
      funext name
      simp only [updatePair]
      split
      · rename_i he
        exact congrArg atoms he.symm
      · split
        · rename_i he
          exact congrArg atoms he.symm
        · rfl
    have hs := ht (atoms (.retract a)) (atoms (.sec a)) (.lam (.var 0))
    rw [hui, Expr.evalClosed, eval_id] at hs
    obtain ⟨r, s, hadm, htarget⟩ := h f ⟨_, _, ha a, fun hz => hsource (hs.symm.trans hz)⟩
    apply observes_iff_admissible.mpr
    refine ⟨_, admissible_updatePair atoms a r s ha hadm, ?_⟩
    have ht := ht r s (unitFunction a)
    rw [Expr.evalClosed, eval_unit] at ht
    simp only [updatePair, reduceCtorEq, ite_true, ite_false] at ht
    exact fun hz => htarget (ht.trans hz)

/-- A separating observer for the open unit can always be chosen as a
finite Böhm tree. The source approximation keeps the original pair
fixed, and its lower bound applies to every proposed replacement pair. -/
theorem contextual_open_unit_iff_finite_observers (a : Nat) :
    Less (n := 1) (.var 0) ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app (.var 0))) ↔
      ∀ test : Bohm 0,
        let f := test.denote Fin.elim0
        (∃ r s : Behavior, Algebra.Admissible r s ∧
          app (app (app f r) s) (Algebra.denote .identity) ≠ ⊥) →
        ∃ r s : Behavior, Algebra.Admissible r s ∧
          app (app (app f r) s) (Algebra.comp s r) ≠ ⊥ := by
  rw [contextual_open_unit_iff_pair_observations]
  constructor
  · intro h b
    exact h (b.denote Fin.elim0)
  · rintro h f ⟨r, s, hadm, success⟩
    have repr (x : Behavior) : ∃ c : Code, ofCode c = x :=
      Quotient.inductionOn x (fun c => ⟨c, rfl⟩)
    obtain ⟨fc, rfl⟩ := repr f
    obtain ⟨rc, rfl⟩ := repr r
    obtain ⟨sc, rfl⟩ := repr s
    have run : Observation.Probe fc [rc, sc, .ofTerm .identity] := by
      apply (Observation.converges_applyArgs _ _).mp
      apply (converges_iff_ne_bot _).mpr
      rw [ofCode_applyArgs]
      simpa only [List.map_cons, List.map_nil, applyList, ← Behavior.denote_eq] using success
    obtain ⟨b, bound, witness⟩ := Observation.bohm_head_cover _ _ run
    have obs := (converges_iff_ne_bot _).mp ((Observation.converges_applyArgs _ _).mpr witness)
    rw [ofCode_applyArgs, Observation.code_compile_bohm] at obs
    have obs' : app (app (app (b.denote Fin.elim0) (ofCode rc)) (ofCode sc))
        (Algebra.denote .identity) ≠ ⊥ := by
      simpa only [List.map_cons, List.map_nil, applyList, ← Behavior.denote_eq] using obs
    obtain ⟨r, s, hadm, hpos⟩ := h b ⟨_, _, hadm, obs'⟩
    have hle := app_mono (app_mono (app_mono bound (le_refl r)) (le_refl s))
      (le_refl (Algebra.comp s r))
    exact ⟨r, s, hadm, fun hz => hpos ((hle.trans_eq hz).antisymm _root_.bot_le)⟩

/-- The shared-pair observation form of the open unit law in `D`: an
observation that succeeds with the identity for some admissible pair also
succeeds, for some admissible pair, with the composite of its components. -/
theorem admissible_unit_observation (f : Behavior)
    (h : ∃ r s : Behavior, Algebra.Admissible r s ∧
      app (app (app f r) s) (Algebra.denote .identity) ≠ ⊥) :
    ∃ r s : Behavior, Algebra.Admissible r s ∧ app (app (app f r) s) (Algebra.comp s r) ≠ ⊥ :=
  (contextual_open_unit_iff_pair_observations 0).mp (contextual_open_unit 0) f h

end Hstar.GenericABind
