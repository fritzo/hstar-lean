module

public import Hstar.LambdaSubstitution

/-!
# Finite syntactic BOT erasure

Erasure replaces selected subterms by BOT while retaining every binder and
join that it traverses. Witnesses are finite data. Capture-avoiding
renaming and simultaneous substitution preserve this relation.
-/

@[expose] public section

namespace Hstar.LambdaKappa

inductive Erases : {n : Nat} → LambdaKappa n → LambdaKappa n → Type where
  | bot {n : Nat} (t : LambdaKappa n) : Erases t .bot
  | var {n : Nat} (v : Fin n) : Erases (.var v) (.var v)
  | top {n : Nat} : Erases (.top : LambdaKappa n) .top
  | app {n : Nat} {f g x y : LambdaKappa n} :
      Erases f g → Erases x y → Erases (.app f x) (.app g y)
  | join {n : Nat} {f g x y : LambdaKappa n} :
      Erases f g → Erases x y → Erases (.join f x) (.join g y)
  | lam {n : Nat} {b c : LambdaKappa (n + 1)} : Erases b c → Erases (.lam b) (.lam c)
  | kon {n : Nat} {b c : LambdaKappa n} : Erases b c → Erases (.kon b) (.kon c)

namespace Erases

def refl {n : Nat} (t : LambdaKappa n) : Erases t t :=
  match t with
  | .var v => .var v
  | .bot => .bot .bot
  | .top => .top
  | .app f x => .app (refl f) (refl x)
  | .join f x => .join (refl f) (refl x)
  | .lam b => .lam (refl b)
  | .kon b => .kon (refl b)

def rename {n m : Nat} {t u : LambdaKappa n} (h : Erases t u) (ρ : Fin n → Fin m) :
    Erases (t.rename ρ) (u.rename ρ) :=
  match h with
  | .bot t => .bot (t.rename ρ)
  | .var v => .var (ρ v)
  | .top => .top
  | .app hf hx => .app (hf.rename ρ) (hx.rename ρ)
  | .join hf hx => .join (hf.rename ρ) (hx.rename ρ)
  | .lam hb => .lam (hb.rename (liftRen ρ))
  | .kon hb => .kon (hb.rename ρ)

def subst {n m : Nat} {t u : LambdaKappa n} (h : Erases t u)
    (σ τ : Fin n → LambdaKappa m) (he : ∀ i, Erases (σ i) (τ i)) :
    Erases (t.subst σ) (u.subst τ) :=
  match h with
  | .bot t => .bot (t.subst σ)
  | .var v => he v
  | .top => .top
  | .app hf hx => .app (hf.subst σ τ he) (hx.subst σ τ he)
  | .join hf hx => .join (hf.subst σ τ he) (hx.subst σ τ he)
  | .lam hb => .lam (hb.subst (liftSub σ) (liftSub τ)
      (fun i => Fin.cases (.var 0) (fun j => (he j).rename Fin.succ) i))
  | .kon hb => .kon (hb.subst σ τ he)

def substZero {n : Nat} {b c : LambdaKappa (n + 1)} {x y : LambdaKappa n}
    (hb : Erases b c) (hx : Erases x y) : Erases (b.substZero x) (c.substZero y) := by
  unfold LambdaKappa.substZero
  apply Erases.subst hb
  intro i
  exact Fin.cases hx (fun j => .var j) i

theorem sound {n : Nat} {t u : LambdaKappa n} (h : Erases t u)
    (env : Fin n → Observation.Behavior) : u.denote env ≤ t.denote env := by
  cases h with
  | bot =>
    change (Algebra.denote .bottom : Observation.Behavior) ≤ _
    rw [Observation.Behavior.denote_bottom]
    exact _root_.bot_le
  | var => exact le_rfl
  | top => exact le_rfl
  | app hf hx => exact Observation.Behavior.app_mono (sound hf env) (sound hx env)
  | join hf hx =>
    rw [LambdaKappa.denote_join, LambdaKappa.denote_join]
    exact sup_le_sup (sound hf env) (sound hx env)
  | lam hb =>
    apply Algebra.le_of_app_le
    intro x
    change Observation.Behavior.app ((LambdaKappa.lam _).denote env) x ≤
      Observation.Behavior.app ((LambdaKappa.lam _).denote env) x
    rw [LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
    exact sound hb (Fin.cases x env)
  | kon hb =>
    apply Algebra.le_of_app_le
    intro x
    change Observation.Behavior.app ((LambdaKappa.kon _).denote env) x ≤
      Observation.Behavior.app ((LambdaKappa.kon _).denote env) x
    rw [LambdaKappa.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact sound hb env

end Erases

inductive ErasedArgs : {n : Nat} → List (LambdaKappa n) → List (LambdaKappa n) → Type where
  | nil {n : Nat} : ErasedArgs ([] : List (LambdaKappa n)) []
  | cons {n : Nat} {t u : LambdaKappa n} {args rest : List (LambdaKappa n)} :
      Erases t u → ErasedArgs args rest → ErasedArgs (t :: args) (u :: rest)

end Hstar.LambdaKappa
