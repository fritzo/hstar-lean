module

public import Hstar.GenericABindClosedRetraction
public import Hstar.GenericABindCounterexamples
import Hstar.AReduction
import Hstar.AdjointPairs
import Hstar.GenericABindAssignedLaws
import Hstar.GenericABindAssignedOrder
import Hstar.GenericABindFullAdequacy
import Hstar.GenericABindRelabel

/-! Closing a pair preserves the closed-operand retraction equation even
when the surrounding callback uses that same pair at other sites. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

private theorem observes_bind_iff_open (body : Expr 2) (hb : body.nameBound = 0)
    (args : List Code) :
    Observes ((args.map Expr.code).foldl Expr.app body.bind) ↔
      Observes ((args.map Expr.code).foldl Expr.app (body.openPair 0)) := by
  let stack := args.map (Expr.code (n := 0))
  have ht : LiveAt 0 body := LiveAt.of_bound hb.le
  have ho : LiveAt 1 (stack.foldl Expr.app (body.openPair 0)) := by
    have aux (t : Expr 0) (h : LiveAt 1 t) (xs : List Code) :
        LiveAt 1 ((xs.map Expr.code).foldl Expr.app t) := by
      induction xs generalizing t with
      | nil => exact h
      | cons x xs ih => exact ih _ (.app h (.code _))
    exact aux _ ht.openPair args
  have he : (stack.foldl Expr.app body.bind).nameBound = 0 := (fold_apps_nameBound _ args).trans hb
  change Converges (stack.foldl Expr.app body.bind).nameBound (stack.foldl Expr.app body.bind) ↔ _
  rw [he, Observes, converges_rebase_iff (LiveAt.of_bound le_rfl) ho]
  constructor
  · rintro ⟨last, head, run⟩
    have h := (exposes_foldl_app body.bind stack [] head).mp run
    rw [List.append_nil] at h
    cases h with
    | bind h =>
      exact ⟨last, head, (exposes_foldl_app (body.openPair 0) stack [] head).mpr
        (by simpa only [List.append_nil] using h)⟩
  · rintro ⟨last, head, run⟩
    have h := (exposes_foldl_app (body.openPair 0) stack [] head).mp run
    rw [List.append_nil] at h
    exact ⟨last, head, (exposes_foldl_app body.bind stack [] head).mpr
      (by simpa only [List.append_nil] using Exposes.bind h)⟩

private theorem eval_bind_le_of_open_less {t u : Expr 2}
    (ht : t.nameBound = 0) (hu : u.nameBound = 0)
    (h : Less (t.openPair 0) (u.openPair 0)) (atoms : Atom → Behavior) :
    t.bind.evalClosed atoms ≤ u.bind.evalClosed atoms := by
  apply (traces_le_iff _ _).mp
  intro args hargs
  have hn := (trace_iff_applyList_ne_bot _ _).mp hargs
  rw [← fold_apps_denote] at hn
  have hobs := (extended_adequacy ((fold_apps_nameBound t.bind args).trans ht) atoms).mpr hn
  have hopen := (observes_bind_iff_open t ht args).mp hobs
  have hclose := (observes_bind_iff_open u hu args).mpr (h.applicative _ hopen)
  have hout := (extended_adequacy ((fold_apps_nameBound u.bind args).trans hu) atoms).mp hclose
  rw [fold_apps_denote] at hout
  exact (trace_iff_applyList_ne_bot _ _).mpr hout

private def callbackBody (d : Code) (value : Expr 2) : Expr 2 :=
  .app (.app (.app (.code d) (.var 1)) (.var 0)) value

private theorem callbackBody_value (d : Code) (value : Expr 2) (atoms : Atom → Behavior)
    (r sectionValue : Behavior) :
    Behavior.app (Behavior.app ((callbackBody d value).lam.lam.denote atoms Fin.elim0) r)
      sectionValue =
    Behavior.app (Behavior.app (Behavior.app (ofCode d) r) sectionValue)
      (value.denote atoms (Fin.cases sectionValue (Fin.cases r Fin.elim0))) := by
  rw [Expr.denote_lam_apply, Expr.denote_lam_apply]
  simp only [callbackBody, Expr.denote_app, Expr.denote_code, Expr.denote_var]
  rfl

private theorem exists_code (x : Behavior) : ∃ c : Code, ofCode c = x :=
  Quotient.inductionOn x (fun c => ⟨c, rfl⟩)

/-- Factor a callback through its pair and the value of the occurrence being
rewritten. The operand value is fixed before the callback chooses the pair. -/
theorem aConstructor_eq_of_closed_retraction (f g context m : Behavior)
    (hf : ∀ r s, applyList f [r, s] =
      applyList context [r, s, Behavior.app r m])
    (hg : ∀ r s, applyList g [r, s] =
      applyList context [r, s, Behavior.app div m]) :
    Behavior.app aConstructor f = Behavior.app aConstructor g := by
  obtain ⟨d, rfl⟩ := exists_code context
  obtain ⟨x, rfl⟩ := exists_code m
  let source := callbackBody d (.app (.var 1) (.code x))
  let result := callbackBody d ((Expr.code x).divApply)
  have hsource : source.nameBound = 0 := rfl
  have hresult : result.nameBound = 0 := rfl
  have h := contextual_retract_closed 0 (.code x) rfl
  have he₁ : Less (source.openPair 0) (result.openPair 0) :=
    h.1.fill (.appRight (.app (.app (.code d) (.atom (.retract 0))) (.atom (.sec 0))) .hole)
  have he₂ : Less (result.openPair 0) (source.openPair 0) :=
    h.2.fill (.appRight (.app (.app (.code d) (.atom (.retract 0))) (.atom (.sec 0))) .hole)
  let atoms : Atom → Behavior := fun _ => ⊥
  have eqf : f = source.lam.lam.evalClosed atoms := by
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [← show applyList f [r, s] = Behavior.app (Behavior.app f r) s from rfl, hf]
    rw [Expr.evalClosed, callbackBody_value, Expr.denote_app, Expr.denote_var, Expr.denote_code]
    rfl
  have eqg : g = result.lam.lam.evalClosed atoms := by
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [← show applyList g [r, s] = Behavior.app (Behavior.app g r) s from rfl, hg]
    rw [Expr.evalClosed, callbackBody_value, Expr.denote_divApply, Expr.denote_code]
    rfl
  rw [eqf, eqg, Expr.evalClosed, Expr.evalClosed, ← Expr.denote_bind, ← Expr.denote_bind]
  exact (eval_bind_le_of_open_less hsource hresult he₁ atoms).antisymm
    (eval_bind_le_of_open_less hresult hsource he₂ atoms)

namespace Context

/-- The indices visible outside the context, as seen at its hole. -/
def outerRen {k n : Nat} : Context k n → Fin n → Fin k
  | .hole => id
  | .appLeft c _ | .appRight _ c | .joinLeft c _ | .joinRight _ c => c.outerRen
  | .lam c => fun i => c.outerRen i.succ
  | .bind c => fun i => c.outerRen i.succ.succ

/-- Replace the hole by one variable from outside the context. -/
private def abstractAt {k n m : Nat} (c : Context k n) (ρ : Fin n → Fin m)
    (hole : Fin m) : Expr m :=
  match c with
  | .hole => .var hole
  | .appLeft c x => .app (c.abstractAt ρ hole) (x.rename ρ)
  | .appRight f c => .app (f.rename ρ) (c.abstractAt ρ hole)
  | .joinLeft c x => .join (c.abstractAt ρ hole) (x.rename ρ)
  | .joinRight f c => .join (f.rename ρ) (c.abstractAt ρ hole)
  | .lam c => .lam (c.abstractAt (Expr.liftRen ρ) hole.succ)
  | .bind c => .bind (c.abstractAt (Expr.liftRen (Expr.liftRen ρ)) hole.succ.succ)

private theorem denote_abstractAt {k n m : Nat} (c : Context k n) (t : Expr k)
    (ρ : Fin n → Fin m) (hole : Fin m) (atoms : Atom → Behavior)
    (env : Fin m → Behavior) (old : Fin n → Behavior)
    (agree : ∀ i, env (ρ i) = old i)
    (fixedHole : ∀ e : Fin k → Behavior, (∀ i, e (c.outerRen i) = old i) →
      t.denote atoms e = env hole) :
    (c.abstractAt ρ hole).denote atoms env = (c.fill t).denote atoms old := by
  induction c generalizing m with
  | hole => exact (fixedHole old (fun _ => rfl)).symm
  | appLeft c x ih | appRight x c ih | joinLeft c x ih | joinRight x c ih =>
    simp only [abstractAt, fill, Expr.denote_app, Expr.denote_join, Expr.denote_rename,
      ih ρ hole env old agree fixedHole, funext agree]
  | lam c ih =>
    simp only [abstractAt, fill]
    apply Behavior.ext
    intro x
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih _ _ _ _ (fun i => Fin.cases rfl agree i)
      (fun e he => fixedHole e (fun i => he i.succ))
  | bind c ih =>
    simp only [abstractAt, fill, Expr.denote_bind]
    congr 1
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply]
    exact ih _ _ _ _ (fun i => Fin.cases rfl (fun j => Fin.cases rfl agree j) i)
      (fun e he => fixedHole e (fun i => he i.succ.succ))

end Context

/-- The pair slot used at the hole is the outer retraction slot. Every
free index of the operand comes from outside that pair binder. -/
theorem contextual_retract_outside_pair {n k : Nat} (c : Context k (n + 2)) (m : Expr n) :
    let x := m.rename (fun i => c.outerRen i.succ.succ)
    let r := Expr.var (c.outerRen (1 : Fin (n + 2)))
    Less (c.fill (r.app x)).bind (c.fill x.divApply).bind ∧
      Less (c.fill x.divApply).bind (c.fill (r.app x)).bind := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_bind, Expr.denote_bind]
  let context := (c.abstractAt Fin.succ 0).lam.lam.lam.denote atoms env
  apply aConstructor_eq_of_closed_retraction _ _ context (m.denote atoms env)
  · intro r s
    simp only [applyList, Expr.denote_lam_apply, context]
    symm
    apply c.denote_abstractAt _ _ _ _ _ _ (fun _ => rfl)
    intro e he
    rw [Expr.denote_app, Expr.denote_var, he 1, Expr.denote_rename]
    rw [show (fun i : Fin n => e (c.outerRen i.succ.succ)) = env from
      funext (fun i => he i.succ.succ)]
    rfl
  · intro r s
    simp only [applyList, Expr.denote_lam_apply, context]
    symm
    apply c.denote_abstractAt _ _ _ _ _ _ (fun _ => rfl)
    intro e he
    rw [Expr.denote_divApply, Expr.denote_rename]
    rw [show (fun i : Fin n => e (c.outerRen i.succ.succ)) = env from
      funext (fun i => he i.succ.succ)]
    rfl

def lambdaDivRewrite : Expr 0 :=
  .bind (.app (.lam ((Expr.var 0).divApply)) (.app (.var 0) (.code .bot)))

/-- A variable bound inside the pair binder can receive its matching section. -/
theorem lambda_div_contextual_rewrite_unsound : ¬ Less lambdaDivRewrite lambdaMismatchSource := by
  intro h
  apply lambda_mismatch_contextual_rewrite_unsound.1
  apply h.observes
  let atoms : Atom → Behavior := fun _ => ⊥
  apply (extended_adequacy (show lambdaDivRewrite.nameBound = 0 from rfl) atoms).mpr
  suffices he : lambdaDivRewrite.evalClosed atoms = ofCode .top by
    rw [he]
    exact _root_.top_ne_bot
  rw [lambdaDivRewrite, Expr.evalClosed, Expr.denote_bind]
  apply aBind_top_of_instance _ [] safety_generated.admissible
  simp only [applyList, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_var, Expr.denote_code,
    Expr.denote_divApply, Fin.cases_zero]
  rw [top_apply, div_top]

end Hstar.GenericABind
