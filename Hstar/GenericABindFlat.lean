module

public import Hstar.GenericABind
import Mathlib.Data.Nat.Basic

/-! Scoping for runs of an SKJ callback after opening one or more pairs.
Combinators can introduce rigid names by underapplication. The terms in
these runs contain no source lambda or pair binder. -/

@[expose] public section

namespace Hstar.GenericABind

def Atom.index : Atom → Nat
  | .rigid a | .retract a | .sec a => a

inductive FlatAt (next : Nat) : Expr 0 → Prop where
  | code (c : Observation.Code) : FlatAt next (.code c)
  | atom (a : Atom) : a.index < next → FlatAt next (.atom a)
  | app {f x} : FlatAt next f → FlatAt next x → FlatAt next (.app f x)

def FlatStack (next : Nat) (xs : List (Expr 0)) : Prop := ∀ x ∈ xs, FlatAt next x

namespace FlatAt

theorem weaken {next last : Nat} {x : Expr 0} (h : FlatAt next x) (hnext : next ≤ last) :
    FlatAt last x := by
  induction h with
  | code c => exact .code c
  | atom a ha => exact .atom a (Nat.lt_of_lt_of_le ha hnext)
  | app _ _ hf hx => exact .app hf hx

theorem round {next : Nat} {x : Expr 0} (h : FlatAt next x) (ns : List Nat) :
    FlatAt next (x.round ns) := by
  induction h with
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

end FlatAt

namespace FlatStack

theorem nil (next : Nat) : FlatStack next [] := by simp [FlatStack]

theorem cons {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hx : FlatAt next x) (hs : FlatStack next xs) : FlatStack next (x :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hs y h

theorem head {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hs : FlatStack next (x :: xs)) : FlatAt next x := hs x (by simp)

theorem tail {next : Nat} {x : Expr 0} {xs : List (Expr 0)}
    (hs : FlatStack next (x :: xs)) : FlatStack next xs := fun y hy => hs y (by simp [hy])

theorem weaken {next last : Nat} {xs : List (Expr 0)} (hs : FlatStack next xs) (h : next ≤ last) :
    FlatStack last xs := fun y hy => (hs y hy).weaken h

theorem append {next : Nat} {xs ys : List (Expr 0)}
    (hx : FlatStack next xs) (hy : FlatStack next ys) : FlatStack next (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht
  · exact hy t ht

end FlatStack

structure Head.Scoped (next last : Nat) (h : Head) : Prop where
  advance : next ≤ last
  args : FlatStack last h.args
  atom : ∀ a, h.atom = some a → a.index < last
  fresh : ∀ z ∈ h.binders, next ≤ z ∧ z < last
  bareRetract : ∀ a, h.atom = some (.retract a) → h.args = []

private theorem Head.scoped_top {next last : Nat} (h : next ≤ last) : Head.Scoped next last .top := by
  refine ⟨h, .nil _, ?_, ?_, ?_⟩ <;> simp [Head.top]

private theorem Head.Scoped.prepend {next last : Nat} {h : Head} (hs : h.Scoped (next + 1) last) :
    (h.withBinder next).Scoped next last := by
  refine ⟨Nat.le_trans (Nat.le_succ next) hs.advance, hs.args, hs.atom, ?_, hs.bareRetract⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨le_rfl, hs.advance⟩
  · obtain ⟨hlo, hhi⟩ := hs.fresh z hz
    exact ⟨Nat.le_trans (Nat.le_succ next) hlo, hhi⟩

private theorem Head.Scoped.lower {next mid last : Nat} {h : Head}
    (hs : h.Scoped mid last) (he : next ≤ mid) : h.Scoped next last :=
  ⟨Nat.le_trans he hs.advance, hs.args, hs.atom,
    fun z hz => ⟨Nat.le_trans he (hs.fresh z hz).1, (hs.fresh z hz).2⟩, hs.bareRetract⟩

/-- Arguments and head atoms read back by the machine refer only to names
already introduced. Its leading lambdas own fresh names. -/
theorem Exposes.scoped {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ht : FlatAt next t) (hx : FlatStack next xs) :
    Head.Scoped next last h := by
  revert ht hx
  refine Exposes.rec
    (motive_1 := fun n t xs l h _ => FlatAt n t → FlatStack n xs → Head.Scoped n l h)
    (motive_2 := fun n t _ l _ => FlatAt n t → n ≤ l)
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
  · intros; cases ‹FlatAt _ (Expr.join _ _)›
  · intros; cases ‹FlatAt _ (Expr.join _ _)›
  · intro next c xs last h _ _ ih _ hx
    apply Head.Scoped.prepend
    apply ih (.code c) ((hx.weaken (Nat.le_succ next)).append ?_)
    exact .cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _)
  · intros; cases ‹FlatAt _ (Expr.lam _)›
  · intros; cases ‹FlatAt _ (Expr.lam _)›
  · intros; cases ‹FlatAt _ (Expr.bind _)›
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
