module

public import Hstar.Oracle.OpenSchemas
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.OpenProof
public import Hstar.Oracle.OpenSound

/-! # Pure combinators realizing the finite schema library -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut.OpenModel
open Ground
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "B" => embed (Algebra.denote Term.b)
local notation "P" => embed (Algebra.denote Term.pair)
local notation "S" => embed (Algebra.denote Term.s)

def point (f a b : Completion) := app (app S (comp f a)) b
def pushCode (a b : Completion) := point S (comp (app B P) a) b
def nodeCode (a b : Completion) :=
  point B (app K (app P (numeral 2))) (pushCode a b)
def wrapCode (p : Completion) :=
  point B (app K (app P (numeral 3))) (comp (embed abstractBody) p)

theorem point_at (f a b x : Completion) :
    app (point f a b) x = app (app f (app a x)) (app b x) := by
  rw [point, subs_apply, comp_apply]

theorem pushCode_at (a b x : Completion) :
    app (pushCode a b) x = push (app a x) (app b x) := by
  rw [pushCode, point_at, comp_apply]
  rfl

theorem nodeCode_at (a b x : Completion) :
    app (nodeCode a b) x = node (app a x) (app b x) := by
  rw [nodeCode, point_at, k_apply, pushCode_at]
  rfl

theorem wrapCode_at (p x : Completion) : app (wrapCode p) x = wrap (app p x) := by
  rw [wrapCode, point_at, k_apply, comp_apply]
  rfl

theorem point_dot (a b x : Completion) :
    app (point B a b) x = comp (app a x) (app b x) := point_at _ _ _ _

/-- Apply the whole signature pointwise to one argument. -/
def lifted : Frame Completion where
  pair := push
  hd := comp hd
  tl := comp tl
  ident := app K I
  first := app K hd
  rest := app K tl
  lit a := app K (frame.lit a)
  dot := point B
  push := pushCode
  node := nodeCode
  wrap := wrapCode
  hd_pair a b := by apply ext_app; intro t; rw [comp_apply, push_at, hd_pair]
  tl_pair a b := by apply ext_app; intro t; rw [comp_apply, push_at, tl_pair]
  assoc a b c := by
    apply ext_app
    intro t
    simp only [point_dot]
    exact frame.assoc _ _ _
  right a := by
    apply ext_app
    intro t
    rw [point_dot, k_apply]
    exact frame.right _
  first_push a b := by
    apply ext_app
    intro t
    rw [point_dot, k_apply, pushCode_at]
    exact frame.first_push _ _
  rest_push a b := by
    apply ext_app
    intro t
    rw [point_dot, k_apply, pushCode_at]
    exact frame.rest_push _ _
  lit_dot a b := by
    apply ext_app
    intro t
    rw [point_dot, k_apply]
    exact frame.lit_dot _ _
  node_dot a b c := by
    apply ext_app
    intro t
    simp only [point_dot, nodeCode_at]
    exact frame.node_dot _ _ _
  wrap_dot a b := by
    apply ext_app
    intro t
    simp only [point_dot, wrapCode_at, pushCode_at, k_apply]
    exact frame.wrap_dot _ _

theorem at_pair (x y t : Completion) :
    app (lifted.pair x y) t = frame.pair (app x t) (app y t) := push_at _ _ _
theorem at_hd (x t : Completion) : app (lifted.hd x) t = frame.hd (app x t) := comp_apply _ _ _
theorem at_tl (x t : Completion) : app (lifted.tl x) t = frame.tl (app x t) := comp_apply _ _ _
theorem at_ident (t : Completion) : app lifted.ident t = frame.ident := k_apply _ _
theorem at_first (t : Completion) : app lifted.first t = frame.first := k_apply _ _
theorem at_rest (t : Completion) : app lifted.rest t = frame.rest := k_apply _ _
theorem at_lit (a : Atom) (t : Completion) : app (lifted.lit a) t = frame.lit a := k_apply _ _
theorem at_dot (x y t : Completion) :
    app (lifted.dot x y) t = frame.dot (app x t) (app y t) := point_dot _ _ _
theorem at_push (x y t : Completion) :
    app (lifted.push x y) t = frame.push (app x t) (app y t) := pushCode_at _ _ _
theorem at_node (x y t : Completion) :
    app (lifted.node x y) t = frame.node (app x t) (app y t) := nodeCode_at _ _ _
theorem at_wrap (x t : Completion) :
    app (lifted.wrap x) t = frame.wrap (app x t) := wrapCode_at _ _

theorem at_quant (b : Bool) (x t : Completion) :
    app (lifted.quant b x) t = frame.quant b (app x t) := by
  cases b <;> simp only [Frame.quant, Bool.false_eq_true, ↓reduceIte, Frame.allNat,
    Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.imp, Frame.neg, Frame.both, Frame.bot,
    Frame.shift, at_wrap, at_dot, at_node, at_lit, at_first, at_rest]

theorem at_rule (l : Label) (x y t : Completion) :
    (Ground.rule lifted x y l).map (fun a => app a t) =
      Ground.rule frame (app x t) (app y t) l := by
  cases l <;> simp only [Ground.rule, Clause.map, List.map_cons, List.map_nil, raw, ctx, lookup,
    fits, seq, Frame.empty, Frame.extend, Frame.collect, Frame.progress, Frame.suc, Frame.mul, Frame.add,
    Frame.row, Frame.zero, Frame.allNat, Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.unit,
    Frame.deny, Frame.imp, Frame.neg, Frame.both, Frame.bot, Frame.inst, Frame.insert,
    Frame.liftEnv, Frame.shift, at_pair, at_lit, at_push, at_dot, at_hd, at_tl,
    at_wrap, at_node, at_first, at_rest, at_ident, at_quant]

theorem at_pack (c : Clause Completion) (t : Completion) :
    app (c.pack lifted) t = (c.map (fun a => app a t)).pack frame := by
  obtain ⟨xs,v⟩ := c
  induction xs with
  | nil => exact (at_pair _ _ _).trans (congrArg₂ frame.pair (at_lit _ _) rfl)
  | cons a xs ih =>
    change app (need lifted a (packet lifted xs v)) t = _
    rw [need, at_pair, at_lit, at_pair]
    exact congrArg (fun r => frame.pair (frame.lit .cast) (frame.pair (app a t) r)) ih

def library : Library frame where
  call := app
  const := app K
  seed l := (Ground.rule lifted hd tl l).pack lifted
  reduce l t := by rw [at_pack, at_rule]; rfl

theorem distinct_tags : Library.Separated frame :=
  ⟨fun e => nomatch lit_inj.mp e⟩

theorem checked : library.Closed (library.universal db) :=
  library.universal_closed distinct_tags k_apply model

end Hstar.Observation.Completion.Cut.OpenModel

namespace Hstar.Power
open Observation Completion Cut Ground OpenModel

theorem schema_sound (q : Pred [])
    (h : library.accepts (library.universal db)
      (Ground.seq frame frame.empty frame.unit (frame.enc (lower q)))) :
    Holds (Γ := []) (fun v => nomatch v) q := by
  rw [Library.accepts, library.universal_const k_apply] at h
  exact open_sound q ((Library.valid_pack distinct_tags db ⟨[],_⟩).mp h (by simp))

end Hstar.Power
