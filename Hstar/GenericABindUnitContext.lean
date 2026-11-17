module

public import Hstar.GenericABindScopedReadback
import Hstar.GenericABindAssignedLaws
import Hstar.GenericABindFullAdequacy
public import Hstar.ABindFieldBoxes
import Hstar.BohmStrictness

/-! The open unit is equivalent to a single closed comparison between
identity and the unit function. The closing observer can receive that
function as one shared argument at its outermost scope. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

private def Context.withArgument {n m : Nat} (c : Context n m) (t : Expr (n + 1)) : Expr (m + 1) :=
  match c with
  | .hole => t
  | .appLeft c x => (c.withArgument t).app (x.rename Fin.castSucc)
  | .appRight f c => (f.rename Fin.castSucc).app (c.withArgument t)
  | .joinLeft c x => (c.withArgument t).join (x.rename Fin.castSucc)
  | .joinRight x c => (x.rename Fin.castSucc).join (c.withArgument t)
  | .lam c => (c.withArgument t).lam
  | .bind c => (c.withArgument t).bind

private theorem snoc_cases {α : Type} {n : Nat} (env : Fin n → α) (f x : α) :
    Fin.snoc (Fin.cases (motive := fun _ => α) x env) f =
      Fin.cases (motive := fun _ => α) x (Fin.snoc env f) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    change f = Fin.cases x (Fin.snoc env f) (Fin.last n).succ
    rw [Fin.cases_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have hk : k.succ.castSucc = k.castSucc.succ := rfl
      simp only [hk, Fin.cases_succ, Fin.snoc_castSucc]

private theorem Context.denote_withArgument {n m : Nat} (c : Context n m)
    {t : Expr (n + 1)} {u : Expr n} (atoms : Atom → Behavior) (f : Behavior)
    (h : ∀ env, t.denote atoms (Fin.snoc env f) = u.denote atoms env)
    (env : Fin m → Behavior) :
    (c.withArgument t).denote atoms (Fin.snoc env f) = (c.fill u).denote atoms env := by
  induction c with
  | hole => exact h env
  | appLeft _ _ ih | appRight _ _ ih =>
    simp only [Context.withArgument, Context.fill, Expr.denote_app, Expr.denote_rename, Fin.snoc_castSucc, ih]
  | joinLeft _ _ ih | joinRight _ _ ih =>
    simp only [Context.withArgument, Context.fill, Expr.denote_join, Expr.denote_rename, Fin.snoc_castSucc, ih]
  | lam _ ih =>
    apply ext
    intro x
    rw [Context.withArgument, Context.fill, Expr.denote_lam_apply, Expr.denote_lam_apply, ← snoc_cases]
    exact ih _
  | bind _ ih =>
    rw [Context.withArgument, Context.fill, Expr.denote_bind, Expr.denote_bind]
    congr 1
    apply ext
    intro r
    apply ext
    intro s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply,
      ← snoc_cases, ← snoc_cases]
    exact ih _

private def callParameter : Expr 2 := (.var 1 : Expr 2).app (.var 0)

private theorem contextual_callParameter (c : Context 1 0) (body : Expr 1) :
    let t := (c.withArgument callParameter).lam.app body.lam
    Less t (c.fill body) ∧ Less (c.fill body) t := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_app, Expr.denote_lam_apply]
  have he (f : Behavior) : Fin.cases (motive := fun _ => Behavior) f env = Fin.snoc env f := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    change f = Fin.snoc (α := fun _ => Behavior) env f (Fin.last 0)
    rw [Fin.snoc_last]
  rw [he]
  apply c.denote_withArgument
  intro env'
  rw [callParameter, Expr.denote_app, Expr.denote_var, Expr.denote_var]
  let f := body.lam.denote atoms env
  change app (Fin.snoc (α := fun _ => Behavior) env' f (Fin.last 1))
    (Fin.snoc (α := fun _ => Behavior) env' f (Fin.castSucc (0 : Fin 1))) = _
  rw [Fin.snoc_last, Fin.snoc_castSucc, Expr.denote_lam_apply]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- A closed comparison of functions suffices for the open unit because
the original observer can share the function across every use of its
argument. -/
theorem contextual_open_unit_iff (a : Nat) :
    Less (n := 1) (.var 0) ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app (.var 0))) ↔
      Less (Expr.lam (.var 0)) (unitFunction a) := by
  constructor
  · intro h
    exact h.lam
  · intro h c hobs
    have hl := contextual_callParameter c (.var 0)
    have hr := contextual_callParameter c ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app (.var 0)))
    exact ((hl.2.trans ((Less.refl _).app h)).trans hr.1).observes hobs

/-- A packed value remains observable until its selector slot is reached,
even if all pending arguments are BOT. -/
theorem packed_stack_ne_bot (n : Nat) (x : Behavior) (xs : List Behavior)
    (hlen : xs.length ≤ n) : applyList (app (ABindFieldBoxes.pack n) x) xs ≠ ⊥ := by
  let fields := xs ++ List.replicate (n - xs.length) (⊤ : Behavior)
  have hfields : fields.length = n := by simp [fields, Nat.add_sub_of_le hlen]
  have h := pack_stack n x ⊤ fields [] hfields
  rw [top_apply, applyList_top, applyList_top] at h
  dsimp only [fields] at h
  rw [List.append_assoc, applyList_append] at h
  intro hz
  rw [hz, applyList_bot] at h
  exact _root_.bot_ne_top h

/-- With a nonempty stack still within width, the decoder of the same
width reaches a TOP selector before its payload selector. -/
theorem decode_packed_stack_eq_top (n : Nat) (x : Behavior) (xs : List Behavior)
    (hpos : 0 < xs.length) (hlen : xs.length ≤ n) :
    app (ABindFieldBoxes.decode n) (applyList (app (ABindFieldBoxes.pack n) x) xs) = ⊤ := by
  rw [ABindFieldBoxes.decode_apply, ← applyList_append]
  apply pack_stack_top
  rw [List.getElem?_append_right hlen, List.getElem?_append_left (by simp; omega)]
  simp [show n - xs.length < n by omega]

end Hstar.GenericABind
