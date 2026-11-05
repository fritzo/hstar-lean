module

public import Hstar.Observation
import Mathlib.Data.List.Forall2

/-!
# Contextual observations and genericity

An unsuccessful term can be replaced by any other term in a successful
context. Consequently every term with no successful head observation is
contextually equivalent to BOT. Dually, a term successful on every stack is
contextually equivalent to TOP.

The replacement proof allows multiple occurrences. This accounts for the
duplication performed by S during evaluation, rather than treating the hole
as if it were used linearly.
-/

@[expose] public section

namespace Hstar.Observation

/-- Simultaneously replace any number of occurrences of t by u. -/
inductive Replace (t u : Code) : Code → Code → Prop where
  | hole : Replace t u t u
  | s : Replace t u .s .s
  | k : Replace t u .k .k
  | j : Replace t u .j .j
  | i : Replace t u .ident .ident
  | b : Replace t u .compose .compose
  | w : Replace t u .copy .copy
  | bot : Replace t u .bot .bot
  | top : Replace t u .top .top
  | app {f g x y : Code} : Replace t u f g → Replace t u x y →
      Replace t u (.app f x) (.app g y)

theorem Replace.refl (t u x : Code) : Replace t u x x := by
  induction x with
  | s => exact .s
  | k => exact .k
  | j => exact .j
  | ident => exact .i
  | compose => exact .b
  | copy => exact .w
  | bot => exact .bot
  | top => exact .top
  | app _ _ ihf ihx => exact .app ihf ihx

theorem Replace.list_refl (t u : Code) (args : List Code) :
    List.Forall₂ (Replace t u) args args :=
  List.forall₂_same.mpr (fun x _ => .refl t u x)

/-- Success transfers through a simultaneous replacement provided it
transfers when a replaced occurrence reaches the head. -/
theorem Succeeds.transfer {t u : Code}
    (hHole : ∀ {args rest}, List.Forall₂ (Replace t u) args rest →
      Succeeds t args → Succeeds u rest)
    {f : Code} {args : List Code} (h : Succeeds f args) :
    ∀ {g rest}, Replace t u f g → List.Forall₂ (Replace t u) args rest →
      Succeeds g rest := by
  induction h with
  | top args =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.top args)
    | top => exact .top _
  | app h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.app h)
    | app hf hx => exact .app (ih hf (.cons hx hs))
  | s h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.s h)
    | s =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hg hs =>
          cases hs with
          | cons hx hs => exact .s (ih (.app (.app hf hx) (.app hg hx)) hs)
  | k h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.k h)
    | k =>
      cases hs with
      | cons hx hs =>
        cases hs with
        | cons _ hs => exact .k (ih hx hs)
  | i h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.i h)
    | i =>
      cases hs with
      | cons hx hs => exact .i (ih hx hs)
  | b h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.b h)
    | b =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hg hs =>
          cases hs with
          | cons hx hs => exact .b (ih (.app hf (.app hg hx)) hs)
  | w h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.w h)
    | w =>
      cases hs with
      | cons hf hs =>
        cases hs with
        | cons hx hs => exact .w (ih (.app (.app hf hx) hx) hs)
  | j_left h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.j_left h)
    | j =>
      cases hs with
      | cons hx hs =>
        cases hs with
        | cons _ hs => exact .j_left (ih hx hs)
  | j_right h ih =>
    intro g rest ht hs
    cases ht with
    | hole => exact hHole hs (.j_right h)
    | j =>
      cases hs with
      | cons _ hs =>
        cases hs with
        | cons hy hs => exact .j_right (ih hy hs)

/-- One-hole applicative contexts over the instrumented language. -/
inductive Context where
  | hole
  | appLeft : Context → Code → Context
  | appRight : Code → Context → Context

namespace Context

def fill (t : Code) : Context → Code
  | .hole => t
  | .appLeft c x => .app (fill t c) x
  | .appRight f c => .app f (fill t c)

def compose (outer inner : Context) : Context :=
  match outer with
  | .hole => inner
  | .appLeft c x => .appLeft (compose c inner) x
  | .appRight f c => .appRight f (compose c inner)

theorem fill_compose (outer inner : Context) (t : Code) :
    (outer.compose inner).fill t = outer.fill (inner.fill t) := by
  induction outer with
  | hole => rfl
  | appLeft _ _ ih => exact congrArg (fun f => Code.app f _) ih
  | appRight _ _ ih => exact congrArg (Code.app _) ih

theorem replace (c : Context) (t u : Code) : Replace t u (c.fill t) (c.fill u) := by
  induction c with
  | hole => exact .hole
  | appLeft _ x ih => exact .app ih (.refl t u x)
  | appRight f _ ih => exact .app (.refl t u f) ih

end Context

/-- Contextual comparison for the concrete finite observation predicate. -/
def Less (t u : Code) : Prop :=
  ∀ c : Context, Converges (c.fill t) → Converges (c.fill u)

def Equiv (t u : Code) : Prop := Less t u ∧ Less u t

theorem Less.refl (t : Code) : Less t t := fun _ h => h

theorem Less.trans {t u v : Code} (htu : Less t u) (huv : Less u v) : Less t v :=
  fun c h => huv c (htu c h)

theorem Less.context {t u : Code} (h : Less t u) (c : Context) :
    Less (c.fill t) (c.fill u) := by
  intro outer ho
  rw [← Context.fill_compose] at ho ⊢
  exact h (outer.compose c) ho

theorem Less.app {f g x y : Code} (hf : Less f g) (hx : Less x y) :
    Less (.app f x) (.app g y) :=
  (hf.context (.appLeft .hole x)).trans (hx.context (.appRight g .hole))

theorem Equiv.refl (t : Code) : Equiv t t := ⟨.refl t, .refl t⟩

theorem Equiv.symm {t u : Code} (h : Equiv t u) : Equiv u t := ⟨h.2, h.1⟩

theorem Equiv.trans {t u v : Code} (h : Equiv t u) (h' : Equiv u v) : Equiv t v :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- An unobservable hole cannot contribute to a successful computation. -/
theorem genericity {t : Code} (ht : ¬ Converges t) (u : Code) : Less t u := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, hn.transfer (fun _ hs => ?_) (c.replace t u) ?_⟩
  · exact (ht ((converges_iff_exists_stack t).mpr ⟨_, hs⟩)).elim
  · exact Replace.list_refl t u _

theorem bot_le (t : Code) : Less .bot t := genericity not_converges_bot t

/-- Success on all argument stacks makes a term maximal in contextual order. -/
theorem le_of_all_stacks {u : Code} (hu : ∀ args, Succeeds u args) (t : Code) :
    Less t u := by
  intro c hc
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, hn.transfer (fun _ _ => hu _) (c.replace t u) ?_⟩
  exact Replace.list_refl t u _

theorem le_top (t : Code) : Less t .top := le_of_all_stacks (fun _ => .top _) t

/-- The bottom characterization needed for DIV's unobservable branch. -/
theorem equiv_bot_iff (t : Code) : Equiv t .bot ↔ ¬ Converges t := by
  constructor
  · intro h ht
    exact not_converges_bot (h.1 .hole ht)
  · intro ht
    exact ⟨genericity ht .bot, bot_le t⟩

theorem equiv_top_of_all_stacks {t : Code} (ht : ∀ args, Succeeds t args) :
    Equiv t .top := ⟨le_top t, le_of_all_stacks ht .top⟩

end Hstar.Observation
