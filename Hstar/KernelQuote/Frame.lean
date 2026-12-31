module

public import Hstar.KernelQuote.Constants

/-! # Every one-hole frame of Lean expressions -/

@[expose] public section
namespace Hstar.KernelQuote

/-- A raw expression zipper. Crossing a binder can capture a loose index. -/
inductive Frame where
  | appFn (arg : Lean.Expr)
  | appArg (fn : Lean.Expr)
  | lamType (n : Lean.Name) (body : Lean.Expr) (info : Lean.BinderInfo)
  | lamBody (n : Lean.Name) (type : Lean.Expr) (info : Lean.BinderInfo)
  | forallType (n : Lean.Name) (body : Lean.Expr) (info : Lean.BinderInfo)
  | forallBody (n : Lean.Name) (type : Lean.Expr) (info : Lean.BinderInfo)
  | letType (n : Lean.Name) (value body : Lean.Expr) (nd : Bool)
  | letValue (n : Lean.Name) (type body : Lean.Expr) (nd : Bool)
  | letBody (n : Lean.Name) (type value : Lean.Expr) (nd : Bool)
  | mdata (data : Lean.MData)
  | proj (n : Lean.Name) (idx : Nat)

def Frame.fill (f : Frame) (x : Lean.Expr) : Lean.Expr :=
  match f with
  | .appFn y => .app x y
  | .appArg y => .app y x
  | .lamType n y i => .lam n x y i
  | .lamBody n y i => .lam n y x i
  | .forallType n y i => .forallE n x y i
  | .forallBody n y i => .forallE n y x i
  | .letType n y z b => .letE n x y z b
  | .letValue n y z b => .letE n y x z b
  | .letBody n y z b => .letE n y z x b
  | .mdata d => .mdata d x
  | .proj n i => .proj n i x

def Frame.slot : Frame → Nat
  | .appFn .. | .lamType .. | .forallType .. | .letType .. | .mdata .. | .proj .. => 0
  | .appArg .. | .lamBody .. | .forallBody .. | .letValue .. => 1
  | .letBody .. => 2

def Frame.extract : Nat → Lean.Expr → Frame
  | 0, .app _ y => .appFn y
  | 1, .app x _ => .appArg x
  | 0, .lam n _ y i => .lamType n y i
  | 1, .lam n x _ i => .lamBody n x i
  | 0, .forallE n _ y i => .forallType n y i
  | 1, .forallE n x _ i => .forallBody n x i
  | 0, .letE n _ y z b => .letType n y z b
  | 1, .letE n x _ z b => .letValue n x z b
  | 2, .letE n x y _ b => .letBody n x y b
  | 0, .mdata d _ => .mdata d
  | 0, .proj n i _ => .proj n i
  | _, x => .appArg x

abbrev Letter := Sum Frame Lean.ConstantVal

def letter : Codec Letter :=
  (natural.pair header).via
    (fun
      | .inl f => (f.slot + 1, ⟨.anonymous,[],f.fill (.bvar 0)⟩)
      | .inr g => (0,g))
    (fun
      | (0,g) => .inr g
      | (i+1,g) => .inl (Frame.extract i g.type))
    (by rintro (f|g); · cases f <;> rfl
        rfl)

end Hstar.KernelQuote
