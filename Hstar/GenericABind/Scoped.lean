module

public import Hstar.GenericABind.Contexts
import Mathlib.Data.Nat.Basic

/-! Well-scoped head exposures. The fresh-name supply is separate from
ordinary de Bruijn depth, including under lambda and ABIND. -/

@[expose] public section

namespace Hstar.GenericABind

theorem Expr.subst_after_rename {n m k : Nat} (t : Expr n)
    (ρ : Fin n → Fin m) (σ : Fin m → Expr k) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) := by
  induction t generalizing m k with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.rename, Expr.subst, hf, hx]
  | lam _ h =>
    simp only [Expr.rename, Expr.subst, h]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | bind _ h =>
    simp only [Expr.rename, Expr.subst, h]
    congr 2
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

theorem Expr.subst_identity {n : Nat} (t : Expr n) : t.subst Expr.var = t := by
  have hlift (m : Nat) : Expr.liftSub (Expr.var (n := m)) = Expr.var := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  induction t with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.subst, hf, hx]
  | lam _ h | bind _ h => simp only [Expr.subst, hlift, h]

private theorem Expr.rename_after_rename {n m k : Nat} (t : Expr n)
    (ρ : Fin n → Fin m) (τ : Fin m → Fin k) :
    (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) := by
  induction t generalizing m k with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.rename, hf, hx]
  | lam _ h =>
    simp only [Expr.rename, h]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | bind _ h =>
    simp only [Expr.rename, h]
    congr 2
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

private theorem liftSub_rename {n m k : Nat} (σ : Fin n → Expr m) (ρ : Fin m → Fin k) :
    (fun i => (Expr.liftSub σ i).rename (Expr.liftRen ρ)) =
      Expr.liftSub (fun i => (σ i).rename ρ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change ((σ j).rename Fin.succ).rename (Expr.liftRen ρ) = ((σ j).rename ρ).rename Fin.succ
  rw [Expr.rename_after_rename, Expr.rename_after_rename]
  rfl

private theorem Expr.rename_after_subst {n m k : Nat} (t : Expr n)
    (σ : Fin n → Expr m) (ρ : Fin m → Fin k) :
    (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) := by
  induction t generalizing m k with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.rename, Expr.subst, hf, hx]
  | lam _ h | bind _ h => simp only [Expr.rename, Expr.subst, h, liftSub_rename]

private theorem liftSub_subst {n m k : Nat} (σ : Fin n → Expr m) (τ : Fin m → Expr k) :
    (fun i => (Expr.liftSub σ i).subst (Expr.liftSub τ)) =
      Expr.liftSub (fun i => (σ i).subst τ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change ((σ j).rename Fin.succ).subst (Expr.liftSub τ) = ((σ j).subst τ).rename Fin.succ
  rw [Expr.subst_after_rename, Expr.rename_after_subst]
  rfl

theorem Expr.subst_after_subst {n m k : Nat} (t : Expr n)
    (σ : Fin n → Expr m) (τ : Fin m → Expr k) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t generalizing m k with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.subst, hf, hx]
  | lam _ h | bind _ h => simp only [Expr.subst, h, liftSub_subst]

def Atom.index : Atom → Nat
  | .rigid a | .retract a | .sec a => a

inductive LiveAt (next : Nat) : {n : Nat} → Expr n → Prop where
  | var {n : Nat} (i : Fin n) : LiveAt next (.var i)
  | code {n : Nat} (c : Observation.Code) : LiveAt next (.code (n := n) c)
  | atom {n : Nat} (a : Atom) : a.index < next → LiveAt next (.atom (n := n) a)
  | app {n : Nat} {f x : Expr n} : LiveAt next f → LiveAt next x → LiveAt next (.app f x)
  | join {n : Nat} {f x : Expr n} : LiveAt next f → LiveAt next x → LiveAt next (.join f x)
  | lam {n : Nat} {b : Expr (n + 1)} : LiveAt next b → LiveAt next (.lam b)
  | bind {n : Nat} {b : Expr (n + 2)} : LiveAt next b → LiveAt next (.bind b)

def LiveStack (next : Nat) (xs : List (Expr 0)) : Prop := ∀ x ∈ xs, LiveAt next x

namespace LiveAt

theorem weaken {next last n : Nat} {x : Expr n} (h : LiveAt next x) (hnext : next ≤ last) :
    LiveAt last x := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom a ha => exact .atom a (Nat.lt_of_lt_of_le ha hnext)
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

theorem round {next n : Nat} {x : Expr n} (h : LiveAt next x) (ns : List Nat) :
    LiveAt next (x.round ns) := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom a ha =>
    cases a with
    | rigid a =>
      rw [Expr.round]
      split
      · exact .code _
      · exact .atom _ ha
    | retract | sec => exact .atom _ ha
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

theorem rename {next n m : Nat} {t : Expr n} (ht : LiveAt next t) (ρ : Fin n → Fin m) :
    LiveAt next (t.rename ρ) := by
  induction ht generalizing m with
  | var => exact .var _
  | code => exact .code _
  | atom a h => exact .atom a h
  | app _ _ hf hx => exact .app (hf _) (hx _)
  | join _ _ hf hx => exact .join (hf _) (hx _)
  | lam _ hb => exact .lam (hb _)
  | bind _ hb => exact .bind (hb _)

private theorem lift {next n m : Nat} {σ : Fin n → Expr m}
    (hσ : ∀ i, LiveAt next (σ i)) : ∀ j, LiveAt next (Expr.liftSub σ j) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact .var _
  · exact (hσ i).rename Fin.succ

theorem subst {next n m : Nat} {t : Expr n} (ht : LiveAt next t)
    (σ : Fin n → Expr m) (hσ : ∀ i, LiveAt next (σ i)) : LiveAt next (t.subst σ) := by
  induction ht generalizing m with
  | var i => exact hσ i
  | code => exact .code _
  | atom a h => exact .atom a h
  | app _ _ hf hx => exact .app (hf _ hσ) (hx _ hσ)
  | join _ _ hf hx => exact .join (hf _ hσ) (hx _ hσ)
  | lam _ hb => exact .lam (hb _ (lift hσ))
  | bind _ hb => exact .bind (hb _ (lift (lift hσ)))

theorem beta {next : Nat} {b : Expr 1} {x : Expr 0} (hb : LiveAt next b) (hx : LiveAt next x) :
    LiveAt next (b.beta x) := hb.subst _ (fun _ => hx)

theorem openPair {next : Nat} {b : Expr 2} (hb : LiveAt next b) :
    LiveAt (next + 1) (b.openPair next) := by
  apply (hb.weaken (Nat.le_succ next)).subst
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .atom _ (Nat.lt_succ_self _)
  · exact .atom _ (Nat.lt_succ_self _)

theorem of_bound {next n : Nat} {t : Expr n} (ht : t.nameBound ≤ next) : LiveAt next t := by
  induction t with
  | var => exact .var _
  | code => exact .code _
  | atom a =>
    apply LiveAt.atom
    cases a <;> exact ht
  | app _ _ hf hx => exact .app (hf (Nat.le_trans (Nat.le_max_left _ _) ht)) (hx (Nat.le_trans (Nat.le_max_right _ _) ht))
  | join _ _ hf hx => exact .join (hf (Nat.le_trans (Nat.le_max_left _ _) ht)) (hx (Nat.le_trans (Nat.le_max_right _ _) ht))
  | lam _ hb => exact .lam (hb ht)
  | bind _ hb => exact .bind (hb ht)

end LiveAt

namespace LiveStack

theorem nil (next : Nat) : LiveStack next [] := by simp [LiveStack]

theorem cons {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hx : LiveAt next x) (hs : LiveStack next xs) : LiveStack next (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hs y h

theorem head {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hs : LiveStack next (x :: xs)) : LiveAt next x := hs x (by simp)

theorem tail {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hs : LiveStack next (x :: xs)) : LiveStack next xs := fun y hy => hs y (by simp [hy])

theorem weaken {next last : Nat} {xs : List (Expr 0)} (hs : LiveStack next xs) (h : next ≤ last) :
    LiveStack last xs := fun y hy => (hs y hy).weaken h

theorem append {next : Nat} {xs ys : List (Expr 0)}
    (hx : LiveStack next xs) (hy : LiveStack next ys) : LiveStack next (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht
  · exact hy t ht

end LiveStack

structure Head.Live (next last : Nat) (h : Head) : Prop where
  advance : next ≤ last
  args : LiveStack last h.args
  atom : ∀ a, h.atom = some a → a.index < last
  fresh : ∀ z ∈ h.binders, next ≤ z ∧ z < last
  bareRetract : ∀ a, h.atom = some (.retract a) → h.args = []

private theorem Head.scoped_top {next last : Nat} (h : next ≤ last) : Head.Live next last .top := by
  refine ⟨h, .nil _, ?_, ?_, ?_⟩ <;> simp [Head.top]

private theorem Head.Live.prepend {next last : Nat} {h : Head} (hs : h.Live (next + 1) last) :
    (h.withBinder next).Live next last := by
  refine ⟨Nat.le_trans (Nat.le_succ next) hs.advance, hs.args, hs.atom, ?_, hs.bareRetract⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨le_rfl, hs.advance⟩
  · obtain ⟨hlo, hhi⟩ := hs.fresh z hz
    exact ⟨Nat.le_trans (Nat.le_succ next) hlo, hhi⟩

private theorem Head.Live.lower {next mid last : Nat} {h : Head}
    (hs : h.Live mid last) (he : next ≤ mid) : h.Live next last :=
  ⟨Nat.le_trans he hs.advance, hs.args, hs.atom,
    fun z hz => ⟨Nat.le_trans he (hs.fresh z hz).1, (hs.fresh z hz).2⟩, hs.bareRetract⟩

/-- Arguments and head atoms read back by the machine refer only to names
already introduced. Its leading lambdas own fresh names. -/
theorem Exposes.live {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : LiveAt next t) (hx : LiveStack next xs) :
    Head.Live next last h := by
  revert ht hx
  refine Exposes.rec
    (motive_1 := fun n t xs l h _ => LiveAt n t → LiveStack n xs → Head.Live n l h)
    (motive_2 := fun n t _ l _ => LiveAt n t → n ≤ l)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _
    exact Head.scoped_top le_rfl
  · intro _ _ _ hbare ht hx
    cases ht with
    | atom a ha => exact ⟨le_rfl, hx, by rintro _ ⟨⟩; exact ha, by simp,
        fun i he => hbare i (Option.some.inj he)⟩
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | app hf hx' => exact ih hf (.cons hx' hx)
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih (.code _) (.cons (.code _) hx)
  · intro _ _ _ _ _ _ _ _ ih _ hx
    exact ih (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail.tail
  · intro _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail
  · intro _ _ _ _ _ _ _ _ ih _ hx
    exact ih (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.head hx.tail.tail
  · intro _ _ _ _ _ _ _ ih _ hx
    exact ih hx.tail.head hx.tail.tail
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | join hf _ => exact ih hf hx
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | join _ hf => exact ih hf hx
  · intro next c xs last h _ _ ih _ hx
    apply Head.Live.prepend
    apply ih (.code c) ((hx.weaken (Nat.le_succ next)).append ?_)
    exact .cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _)
  · intro _ _ _ _ _ _ _ ih ht hx
    cases ht with | lam hb => exact ih (hb.beta hx.head) hx.tail
  · intro next _ _ _ _ ih ht _
    cases ht with
    | lam hb => exact (ih ((hb.weaken (Nat.le_succ next)).beta (.atom _ (Nat.lt_succ_self _)))
        (.nil _)).prepend
  · intro next _ _ _ _ _ ih ht hx
    cases ht with
    | bind hb => exact (ih hb.openPair (hx.weaken (Nat.le_succ next))).lower (Nat.le_succ next)
  · intro _ _ _ _ _ _ _ _ ih _ hx
    exact Head.scoped_top (ih hx.head (.nil _)).advance
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ _ hx
    have ha := ih₁ hx.head (.nil _)
    exact (ih₂ (ha.args.head.round _) (hx.tail.weaken ha.advance)).lower ha.advance
  · intro _ _ _ _ _ _ _ _ _ _ arg _ _ _ hfield _ _ ih₁ ih₂ _ hx
    have ha := ih₁ hx.head (.nil _)
    exact Head.scoped_top (Nat.le_trans ha.advance
      (ih₂ ((ha.args.tail arg (List.mem_of_getElem? hfield)).round _)))
  · intro _ _ _ _ _ _ _ ih ht
    exact (ih ht (.nil _)).advance
  · intro _ _ _ _ _ _ _ arg _ _ _ _ hfield _ _ ih₁ ih₂ ht
    have ha := ih₁ ht (.nil _)
    exact Nat.le_trans ha.advance (ih₂ ((ha.args arg (List.mem_of_getElem? hfield)).round _))

end Hstar.GenericABind
