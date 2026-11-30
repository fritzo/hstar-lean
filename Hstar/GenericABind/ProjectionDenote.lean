module

public import Hstar.GenericABind.Projection
public import Hstar.GenericABind.Assigned

/-! Exact denotation of the clocked projection, including finite dynamic
choice at every occurrence of a pair binder. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

private theorem denoteWith_app {n : Nat} (f x : Expr n) (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    (f.app x).denoteWith ctor atoms env = app (f.denoteWith ctor atoms env) (x.denoteWith ctor atoms env) := rfl

private theorem denoteWith_join {n : Nat} (f x : Expr n) (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    (f.join x).denoteWith ctor atoms env = f.denoteWith ctor atoms env ⊔ x.denoteWith ctor atoms env :=
  Behavior.j_apply _ _

private theorem denoteWith_rename {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) (ctor : Behavior)
    (atoms : Atom → Behavior) (env : Fin m → Behavior) :
    (t.rename ρ).denoteWith ctor atoms env = t.denoteWith ctor atoms (fun i => env (ρ i)) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => simp only [Expr.rename, denoteWith_app, hf, hx]
  | join _ _ hf hx => simp only [Expr.rename, denoteWith_join, hf, hx]
  | lam _ ih =>
    apply Behavior.ext
    intro x
    rw [Expr.rename, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | bind _ ih =>
    rw [Expr.rename, Expr.denoteWith_bind, Expr.denoteWith_bind]
    congr 1
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply,
      Expr.denoteWith_lam_apply, ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem LiveAt.denoteWith_congr_atoms {next n : Nat} {t : Expr n} (h : LiveAt next t)
    (ctor : Behavior) {atoms atoms' : Atom → Behavior}
    (he : ∀ a, a.index < next → atoms a = atoms' a) (env : Fin n → Behavior) :
    t.denoteWith ctor atoms env = t.denoteWith ctor atoms' env := by
  induction h with
  | var | code => rfl
  | atom a ha => exact he a ha
  | app _ _ hf hx => simp only [denoteWith_app, hf, hx]
  | join _ _ hf hx => simp only [denoteWith_join, hf, hx]
  | lam _ ih =>
    apply Behavior.ext
    intro x
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, ih]
  | bind _ ih =>
    rw [Expr.denoteWith_bind, Expr.denoteWith_bind]
    congr 1
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply,
      Expr.denoteWith_lam_apply, ih]

private theorem denoteWith_genericA (ctor : Behavior) (atoms : Atom → Behavior) :
    genericA.denoteWith ctor atoms Fin.elim0 = ctor := by
  apply Behavior.ext
  intro f
  rw [genericA, Expr.denoteWith_lam_apply, Expr.denoteWith_bind]
  congr 1
  apply Behavior.ext
  intro r
  apply Behavior.ext
  intro s
  rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply]
  rfl

theorem CodeProjection.eval {ps : List PairChoice} {env : CodeAssignment} {n : Nat}
    {t : Expr n} {p : HeadExpr (Fin n)} (h : CodeProjection ps env t p) (values : Fin n → Behavior) :
    p.eval values = t.denoteWith (PairChoice.joinValue ps) (fun a => ofCode (env a)) values := by
  induction h with
  | var | atom => rfl
  | code c =>
    change ofCode c = Algebra.denote c.erase
    exact (Behavior.sound c.erase_equiv).symm.trans (Behavior.denote_eq _).symm
  | constructorCode n =>
    have he : (fun i : Fin 0 => values (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [denoteWith_rename, he, denoteWith_genericA]
    exact (Behavior.denote_eq _).symm
  | app _ _ hf hx => simp only [HeadExpr.eval, denoteWith_app, hf, hx]
  | join _ _ hf hx =>
    simp only [HeadExpr.eval, denoteWith_join, hf, hx]
    exact Behavior.j_apply _ _
  | lam _ ih =>
    apply Behavior.ext
    intro x
    rw [HeadExpr.eval_abstract_apply, Expr.denoteWith_lam_apply, ih]
  | bind _ ih =>
    rw [Expr.denoteWith_bind]
    change Behavior.app (ofCode (pairChoiceCode ps)) _ = Behavior.app (PairChoice.joinValue ps) _
    have hctor : ofCode (pairChoiceCode ps) = PairChoice.joinValue ps := (Behavior.denote_eq _).symm
    rw [hctor]
    congr 1
    apply Behavior.ext
    intro r
    apply Behavior.ext
    intro s
    rw [HeadExpr.eval_abstract_apply, HeadExpr.eval_abstract_apply, Expr.denoteWith_lam_apply,
      Expr.denoteWith_lam_apply, ih]
  | @frozen n t c ht ih =>
    have he : (fun i : Fin 0 => values (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [denoteWith_rename, he, ← ih]
    have hf : (fun i : Fin 0 => ofCode (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simpa only [HeadExpr.eval, hf] using (HeadExpr.eval_instantiate Fin.elim0 c).symm

  | primitive h => exact h.elim

theorem CodeProjection.exists_template (ps : List PairChoice) (env : CodeAssignment)
    {n : Nat} (t : Expr n) : ∃ p, CodeProjection ps env t p := by
  induction t with
  | var i => exact ⟨_, .var i⟩
  | code c => exact ⟨_, .code c⟩
  | atom a => exact ⟨_, .atom a⟩
  | app _ _ hf hx =>
    obtain ⟨_, hf⟩ := hf
    obtain ⟨_, hx⟩ := hx
    exact ⟨_, .app hf hx⟩
  | join _ _ hf hx =>
    obtain ⟨_, hf⟩ := hf
    obtain ⟨_, hx⟩ := hx
    exact ⟨_, .join hf hx⟩
  | lam _ ih =>
    obtain ⟨_, ih⟩ := ih
    exact ⟨_, .lam ih⟩
  | bind _ ih =>
    obtain ⟨_, ih⟩ := ih
    exact ⟨_, .bind ih⟩

end Hstar.GenericABind
