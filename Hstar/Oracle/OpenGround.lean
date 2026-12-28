module

public import Hstar.Oracle.OpenKernel

/-! # The ground algebra modulo the finite congruence alone -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut.Ground

inductive Tree where
  | ident | first | rest
  | lit (a : Atom)
  | hd (x : Tree)
  | tl (x : Tree)
  | wrap (x : Tree)
  | pair (x y : Tree)
  | dot (x y : Tree)
  | push (x y : Tree)
  | node (x y : Tree)

open Tree
variable {U : Type} (m : Frame U)

def read : Tree → U
  | .ident => m.ident
  | .first => m.first
  | .rest => m.rest
  | .lit a => m.lit a
  | .hd x => m.hd (read x)
  | .tl x => m.tl (read x)
  | .wrap x => m.wrap (read x)
  | .pair x y => m.pair (read x) (read y)
  | .dot x y => m.dot (read x) (read y)
  | .push x y => m.push (read x) (read y)
  | .node x y => m.node (read x) (read y)

inductive Rewrite : Tree → Tree → Prop where
  | refl (a : Tree) : Rewrite a a
  | symm {a b} : Rewrite a b → Rewrite b a
  | trans {a b c} : Rewrite a b → Rewrite b c → Rewrite a c
  | hdCong {a b} : Rewrite a b → Rewrite (.hd a) (.hd b)
  | tlCong {a b} : Rewrite a b → Rewrite (.tl a) (.tl b)
  | wrapCong {a b} : Rewrite a b → Rewrite (.wrap a) (.wrap b)
  | pairCong {a b c d} : Rewrite a c → Rewrite b d → Rewrite (.pair a b) (.pair c d)
  | dotCong {a b c d} : Rewrite a c → Rewrite b d → Rewrite (.dot a b) (.dot c d)
  | pushCong {a b c d} : Rewrite a c → Rewrite b d → Rewrite (.push a b) (.push c d)
  | nodeCong {a b c d} : Rewrite a c → Rewrite b d → Rewrite (.node a b) (.node c d)
  | hd_pair (a b : Tree) : Rewrite (.hd (.pair a b)) (a)
  | tl_pair (a b : Tree) : Rewrite (.tl (.pair a b)) (b)
  | assoc (a b c : Tree) : Rewrite (.dot (.dot a b) c) (.dot a (.dot b c))
  | right (a : Tree) : Rewrite (.dot a .ident) (a)
  | first_push (a b : Tree) : Rewrite (.dot .first (.push a b)) (a)
  | rest_push (a b : Tree) : Rewrite (.dot .rest (.push a b)) (b)
  | lit_dot (a : Atom) (b : Tree) : Rewrite (.dot (.lit a) b) (.lit a)
  | node_dot (a b c : Tree) : Rewrite (.dot (.node a b) c) (.node (.dot a c) (.dot b c))
  | wrap_dot (a b : Tree) : Rewrite (.dot (.wrap a) b) (.wrap (.dot a (.push .first (.dot b .rest))))

theorem Rewrite.sound {a b : Tree} (h : Rewrite a b) : read m a = read m b := by
  induction h with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | hdCong _ h => exact congrArg m.hd h
  | tlCong _ h => exact congrArg m.tl h
  | wrapCong _ h => exact congrArg m.wrap h
  | pairCong _ _ h k => exact congrArg₂ m.pair h k
  | dotCong _ _ h k => exact congrArg₂ m.dot h k
  | pushCong _ _ h k => exact congrArg₂ m.push h k
  | nodeCong _ _ h k => exact congrArg₂ m.node h k
  | hd_pair a b => exact m.hd_pair (read m a) (read m b)
  | tl_pair a b => exact m.tl_pair (read m a) (read m b)
  | assoc a b c => exact m.assoc (read m a) (read m b) (read m c)
  | right a => exact m.right (read m a)
  | first_push a b => exact m.first_push (read m a) (read m b)
  | rest_push a b => exact m.rest_push (read m a) (read m b)
  | lit_dot a b => exact m.lit_dot a (read m b)
  | node_dot a b c => exact m.node_dot (read m a) (read m b) (read m c)
  | wrap_dot a b => exact m.wrap_dot (read m a) (read m b)

instance setoid : Setoid Tree := ⟨Rewrite, ⟨Rewrite.refl, Rewrite.symm, Rewrite.trans⟩⟩
abbrev Term := Quotient setoid

def free : Frame Term where
  ident := ⟦Tree.ident⟧
  first := ⟦Tree.first⟧
  rest := ⟦Tree.rest⟧
  lit a := ⟦Tree.lit a⟧
  hd := Quotient.map Tree.hd (fun _ _ h => Rewrite.hdCong h)
  tl := Quotient.map Tree.tl (fun _ _ h => Rewrite.tlCong h)
  wrap := Quotient.map Tree.wrap (fun _ _ h => Rewrite.wrapCong h)
  pair := Quotient.map₂ Tree.pair (fun _ _ h _ _ k => Rewrite.pairCong h k)
  dot := Quotient.map₂ Tree.dot (fun _ _ h _ _ k => Rewrite.dotCong h k)
  push := Quotient.map₂ Tree.push (fun _ _ h _ _ k => Rewrite.pushCong h k)
  node := Quotient.map₂ Tree.node (fun _ _ h _ _ k => Rewrite.nodeCong h k)
  hd_pair a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.hd_pair a b)
  tl_pair a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.tl_pair a b)
  assoc a b c := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    exact Quotient.sound (Rewrite.assoc a b c)
  right a := by
    induction a using Quotient.inductionOn with | _ a =>
    exact Quotient.sound (Rewrite.right a)
  first_push a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.first_push a b)
  rest_push a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.rest_push a b)
  lit_dot a b := by
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.lit_dot a b)
  node_dot a b c := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    induction c using Quotient.inductionOn with | _ c =>
    exact Quotient.sound (Rewrite.node_dot a b c)
  wrap_dot a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (Rewrite.wrap_dot a b)

def eval : Term → U := Quotient.lift (read m) (fun _ _ h => Rewrite.sound m h)

theorem eval_hd (x : Term) :
    eval m (free.hd x) = m.hd (eval m x) := by
  induction x using Quotient.inductionOn with | _ x =>
  rfl

theorem eval_tl (x : Term) :
    eval m (free.tl x) = m.tl (eval m x) := by
  induction x using Quotient.inductionOn with | _ x =>
  rfl

theorem eval_wrap (x : Term) :
    eval m (free.wrap x) = m.wrap (eval m x) := by
  induction x using Quotient.inductionOn with | _ x =>
  rfl

theorem eval_pair (x y : Term) :
    eval m (free.pair x y) = m.pair (eval m x) (eval m y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  rfl

theorem eval_dot (x y : Term) :
    eval m (free.dot x y) = m.dot (eval m x) (eval m y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  rfl

theorem eval_push (x y : Term) :
    eval m (free.push x y) = m.push (eval m x) (eval m y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  rfl

theorem eval_node (x y : Term) :
    eval m (free.node x y) = m.node (eval m x) (eval m y) := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  rfl

end Hstar.Observation.Completion.Cut.Ground
