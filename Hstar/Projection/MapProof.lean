module

public import Hstar.Projection.ListTransfer
public import Hstar.Projection.Transfer

/-! # Map fusion by list induction in the dependent calculus

All terms refer to one type and two arbitrary endomorphisms.
The recursive branch takes a head, a tail and a recursive result.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC.Maps
open Representation
variable {n : ℕ} {g : Ctx n}
local notation "V" => Exp.var
local notation "R" => Raw.var
local notation "L" => Raw.data Kind.list

structure Vars (n : ℕ) where
  d : Fin n
  f : Fin n
  g : Fin n

inductive Op where
  | first
  | second
  | both

namespace Vars
variable (v : Vars n)

def up : Vars (n + 1) := ⟨v.d.succ,v.f.succ,v.g.succ⟩
def fn (d : Fin n) : Raw n := .pi (R d) (R d.succ)
def ls := L (R v.d)

def act (o : Op) (x : Raw n) : Raw n :=
  match o with
  | .first => .app (R v.f) x
  | .second => .app (R v.g) x
  | .both => .app (R v.g) (.app (R v.f) x)

def cell (o : Op) (i j : Fin n) := Raw.cons (v.act o (R i)) (R j)
def result (o : Op) (i : Fin n) := Raw.lam v.ls (v.up.cell o i.succ 0)
def tail (o : Op) (i : Fin n) := Raw.lam v.ls (v.up.result o i.succ)
def step (o : Op) := Raw.lam (R v.d) (v.up.tail o 0)
def map (o : Op) (xs : Raw n) := Raw.recur .list (R v.d) .nil (v.step o) xs
def motive := Raw.eq (v.up.map .second (v.up.map .first (R 0))) (v.up.map .both (R 0))

structure OK (g : Ctx n) : Prop where
  small : Derives g (.has (V v.d) (g.level 0))
  left : Derives g (.has (V v.f) (fn v.d).emit)
  right : Derives g (.has (V v.g) (fn v.d).emit)

variable {v}
abbrev At (g : Ctx n) (x : Exp n) (d : Fin n) := Derives g (.has x (V d))
abbrev InList (g : Ctx n) (x : Exp n) (d : Fin n) := Derives g (.has x (.list (V d)))

theorem OK.more (h : v.OK g) {a : Exp n} : v.up.OK (g.ext a) :=
  ⟨.weaken h.small,.convert (.weaken h.left) (.raw (fn v.d).wk),
    .convert (.weaken h.right) (.raw (fn v.d).wk)⟩

theorem OK.applyOp (h : v.OK g) (o : Op) {i : Fin n} (x : At g (V i) v.d) :
    At g (v.act o (R i)).emit v.d := by
  cases o
  · exact .convert (.app h.left x) (.cancel (V v.d) _)
  · exact .convert (.app h.right x) (.cancel (V v.d) _)
  exact .convert (.app h.right (.convert (.app h.left x) (.cancel (V v.d) _))) (.cancel (V v.d) _)

theorem OK.last (h : v.OK g) {i : Fin n} (o : Op) (x : At g (V i) v.d) :
    InList (g.ext v.ls.emit) (v.up.cell o i.succ 0).emit v.d.succ :=
  .cons h.more.small (h.more.applyOp o (i := i.succ) (.weaken x)) (.convert .var (.raw v.ls.wk))

theorem OK.inner (h : v.OK g) {i : Fin n} (o : Op) (x : At g (V i) v.d) :
    Derives g (.has (v.result o i).emit (.pi v.ls.emit v.up.ls.emit)) :=
  .lam (.list h.small) (.list h.more.small) (h.last o x)

theorem OK.outer (h : v.OK g) {i : Fin n} (o : Op) (x : At g (V i) v.d) :
    Derives g (.has (v.tail o i).emit (.pi v.ls.emit (.pi v.up.ls.emit v.up.up.ls.emit))) :=
  .lam (.list h.small) (.pi (.list h.more.small) (.list h.more.more.small))
    (h.more.inner o (i := i.succ) (.weaken x))

theorem OK.typed (h : v.OK g) (o : Op) {xs : Raw n} (x : InList g xs.emit v.d) :
    InList g (v.map o xs).emit v.d := by
  have t : Derives g (.has (v.step o).emit (.branch .list (V v.d) v.up.ls.emit)) :=
    .convert (.lam h.small (.pi (.list h.more.small)
      (.pi (.list h.more.more.small) (.list h.more.more.more.small)))
      (h.more.outer o (i := 0) .var))
      (.symm (.raw (.pi (R v.d) (.pi (L (R v.d).wk) (.pi v.up.ls.under
        (v.up.ls.under.under.inst (.cons (R 1) (R 0))).wk)))))
  exact .convert (.recursor (k := .list) (p := v.up.ls.emit) h.small (.list h.more.small)
    (.convert (.nil h.small) (.symm (.plug v.up.ls .nil))) t x) (.plug v.up.ls _)

abbrev Same (g : Ctx n) (x y : Raw n) := Derives g (proves (.eq x.emit y.emit))

theorem OK.empty (h : v.OK g) (o : Op) : Same g (v.map o .nil) .nil :=
  .eqSymm (.eqIntro (.nil h.small) (.symm (.iotaNil .list (V v.d) .nil (v.step o).emit)))

theorem OK.node (h : v.OK g) (o : Op) {i : Fin n} (ha : At g (V i) v.d)
    {xs : Raw n} (hx : InList g xs.emit v.d) :
    Same g (v.map o (.cons (R i) xs)) (.cons (v.act o (R i)) (v.map o xs)) := by
  have a : Derives g (.conv (.app (v.step o).emit (V i)) (v.tail o i).emit) := by
    cases o <;> exact .trans (.beta (h.more.outer _ (i := 0) .var) ha) (.plug (v.up.tail _ 0) _)
  have b : Derives g (.conv (.app (v.tail o i).emit xs.emit) (v.result o i).emit) := by
    cases o <;> exact .trans (.beta (h.more.inner _ (i := i.succ) (.weaken ha)) hx)
      (.plug (v.up.result _ i.succ) _)
  have c : Derives g (.conv (.app (v.result o i).emit (v.map o xs).emit)
      (.cons (v.act o (R i)).emit (v.map o xs).emit)) := by
    cases o <;> exact .trans (.beta (h.last _ ha) (h.typed _ hx)) (.plug (v.up.cell _ i.succ 0) _)
  exact .eqIntro (h.typed o (xs := .cons (R i) xs) (.cons h.small ha hx))
    (.trans (.iotaNode (k := .list) .nil (v.step o).emit h.small ha hx)
      (.trans (.congr (.trans (.congr a (.refl _)) b) (.refl _)) c))

theorem OK.composite (h : v.OK g) {i j : Fin n} (ha : At g (V i) v.d)
    (hx : InList g (V j) v.d) :
    Same g (v.map .second (.cons (v.act .first (R i)) (v.map .first (R j))))
      (.cons (v.act .both (R i)) (v.map .second (v.map .first (R j)))) := by
  have t := h.more.node (g := g.ext (V v.d)) .second (i := 0) .var
    (xs := v.up.map .first (R j.succ))
    (h.more.typed .first (xs := R j.succ) (.convert (.weaken hx) (.raw v.ls.wk)))
  let p := Raw.eq (v.up.map .second (.cons (R 0) (v.up.map .first (R j.succ))))
    (.cons (v.up.act .second (R 0)) (v.up.map .second (v.up.map .first (R j.succ))))
  have u := Derives.subst (t := .nil) (b := p.emit) t (h.applyOp .first ha)
  exact .convert (.reduce u (.plug .nil _)) (.plug p _)

theorem throughMap {x y : Raw n} (h : Same g x y) (v : Vars n) :
    Same g (v.map .second x) (v.map .second y) := by
  have normal (z : Raw n) :
      (v.up.map .second (R 0)).expand (Fin.cases z.emit V) = (v.map .second z).emit := by
    change Exp.recur .list (V v.d) .nil
      ((v.up.step .second).expand (Fin.cases z.emit V)) z.emit =
        Exp.recur .list (V v.d) .nil (v.step .second).emit z.emit
    exact congrArg (fun s => Exp.recur .list (V v.d) .nil s z.emit) rfl
  have i := Derives.eqArg (v.up.map .second (R 0)) h
  rw [normal,normal] at i
  exact i

theorem throughCons {x y : Raw n} (h : Same g x y) (v : Vars n) (i : Fin n) :
    Same g (.cons (v.act .both (R i)) x) (.cons (v.act .both (R i)) y) :=
  .eqArg (.cons (v.up.act .both (R i.succ)) (R 0)) h

theorem OK.fuseCell (h : v.OK g) {i j : Fin n} (ha : At g (V i) v.d)
    (hx : InList g (V j) v.d)
    (ih : Same g (v.map .second (v.map .first (R j))) (v.map .both (R j))) :
    Same g (v.map .second (v.map .first (.cons (R i) (R j))))
      (v.map .both (.cons (R i) (R j))) := by
  have a := h.node .first ha (xs := R j) hx
  have b := h.node .both ha (xs := R j) hx
  exact .eqTrans (throughMap a v)
    (.eqTrans (h.composite ha hx) (.eqTrans
      (throughCons ih v i) (.eqSymm b)))

theorem OK.fuseNil (h : v.OK g) :
    Same g (v.map .second (v.map .first .nil)) (v.map .both .nil) :=
  .eqTrans (throughMap (h.empty .first) v)
    (.eqTrans (h.empty .second) (.eqSymm (h.empty .both)))

theorem OK.equation (h : v.OK g) {i : Fin n} (hx : InList g (V i) v.d) :
    Derives g (.has (.eq (v.map .second (v.map .first (R i))).emit
      (v.map .both (R i)).emit) .prop) :=
  .equal (h.typed .second (xs := v.map .first (R i)) (h.typed .first (xs := R i) hx))
    (h.typed .both (xs := R i) hx)

theorem OK.fusion (h : v.OK g) {i : Fin n} (hx : InList g (V i) v.d) :
    Same g (v.map .second (v.map .first (R i))) (v.map .both (R i)) := by
  let b := (g.ext (V v.d)).ext v.ls.emit.wk
  have t : InList b (V 0) v.up.up.d := .convert .var (.raw v.ls.wk.wk)
  have j : Derives b (.has v.motive.under.emit .prop) :=
    .reduce (h.more.more.equation (i := 0) t) (.symm (.raw v.motive.under))
  have m : Derives (b.ext v.motive.under.emit) (proves (v.motive.under.wk.expand V)) :=
    .convert (.hyp j) (.raw v.motive.under.wk)
  have a : At (b.ext v.motive.under.emit) (V 2) v.up.up.up.d := .weaken (.weaken .var)
  have s := h.more.more.more.fuseCell (i := 2) (j := 1) a
    (.convert (.weaken t) (.raw v.up.up.ls.wk)) m
  exact .convert (.induction (k := .list) v.motive.emit h.small hx
    (h.more.equation (i := 0) (.convert .var (.raw v.ls.wk)))
    (.convert h.fuseNil (.symm (.plug v.motive .nil)))
    (.convert s (.symm (.plug v.motive.under.under.under _)))) (.plug v.motive _)

end Vars

def vars : Vars 13 := ⟨3,2,1⟩

theorem formed : Formed context :=
  .ext (L (R (2 : Fin 12))) (.ext (Vars.fn (1 : Fin 11)) (.ext (Vars.fn (0 : Fin 10))
    (.ext (R (1 : Fin 9)) .root (.univ 0 1 (by decide)))
      (.pi (i := 0) .var (.weaken .var)))
    (.pi (i := 0) (.weaken .var) (.weaken (.weaken .var))))
    (.list (i := 0) (.weaken (.weaken .var)))

theorem params : vars.OK context :=
  ⟨.weaken (.weaken (.weaken .var)),
    .convert (.weaken (.weaken .var)) (.raw (Vars.fn (0 : Fin 10)).wk.wk.wk),
    .convert (.weaken .var) (.raw (Vars.fn (1 : Fin 11)).wk.wk)⟩

theorem input : Vars.InList context (V 0) vars.d :=
  .convert .var (.raw (L (R (2 : Fin 12))).wk)

def equation := Raw.eq (vars.map .second (vars.map .first (R 0))) (vars.map .both (R 0))

theorem checked : Raw.Proved context equation :=
  ⟨⟨formed,params.equation (i := 0) input⟩,params.fusion (i := 0) input⟩

theorem derivation : Derives context (goal (.twice [true] [false]) (.once [true, false])) :=
  checked.2

theorem replay (f g : Term) : Arithmetic.Projects levels (maps f g) :=
  mapMap f g derivation

open Reflection Work in
theorem universal : Proves Unified.bundle (truth (CIC.target context (proves equation.emit))) :=
  Raw.transfer checked

end Hstar.Observation.Completion.Projection.CIC.Maps
