module

public import Hstar.KernelQuote.Expression

/-! # Application contexts for closed programs -/

@[expose] public section
namespace Hstar.KernelQuote

inductive Frame where
  | appFn (arg : Program)
  | appArg (fn : Program)

def Frame.fill (f : Frame) (x : Program) : Program :=
  match f with
  | .appFn y => .app x y
  | .appArg y => .app y x

abbrev Letter := Sum Frame Program

def letter : Codec Letter :=
  (natural.pair program).via
    (fun
      | .inl (.appFn y) => (1,y)
      | .inl (.appArg y) => (2,y)
      | .inr g => (0,g))
    (fun
      | (0,g) => .inr g
      | (1,y) => .inl (.appFn y)
      | (_,y) => .inl (.appArg y))
    (by rintro (f|g); · cases f <;> rfl
        rfl)

end Hstar.KernelQuote
