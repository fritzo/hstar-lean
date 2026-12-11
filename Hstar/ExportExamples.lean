module

public import Hstar.GuardedExport

/-! # Guarded equations for Boolean operations and natural-number addition -/

@[expose] public noncomputable section

namespace Hstar.GuardedExport.Examples

open TestingLogic

def boolOr : Expr (.prod .bool .bool) .bool :=
  .ite (.first .bool .bool) (.bool _ true) (.second .bool .bool)

theorem boolOr_eval (a b : Bool) : boolOr.eval (a, b) = (a || b) := by
  cases a <;> rfl

def boolNot : Expr .bool .bool := .ite (.id _) (.bool _ false) (.bool _ true)

theorem boolNot_eval (a : Bool) : boolNot.eval a = !a := by cases a <;> rfl

def boolExcludedMiddle : Expr .bool .bool := .comp boolOr (.pair (.id _) boolNot)

theorem bool_excluded_middle_guarded : GuardedEq Ty.bool.guard
    boolExcludedMiddle.castInput (Expr.bool .bool true).castInput := by
  apply guarded_compile_eq
  intro b
  cases b <;> rfl

def boolOrAssocLeft : Expr (.prod (.prod .bool .bool) .bool) .bool :=
  .comp boolOr (.pair (.comp boolOr (.first _ _)) (.second _ _))

def boolOrAssocRight : Expr (.prod (.prod .bool .bool) .bool) .bool :=
  .comp boolOr (.pair (.comp (.first _ _) (.first _ _))
    (.comp boolOr (.pair (.comp (.second _ _) (.first _ _)) (.second _ _))))

theorem bool_or_assoc_guarded : GuardedEq (Ty.prod (.prod .bool .bool) .bool).guard
    boolOrAssocLeft.castInput boolOrAssocRight.castInput := by
  apply guarded_compile_eq
  rintro ⟨⟨a, b⟩, c⟩
  change boolOr.eval (boolOr.eval (a, b), c) = boolOr.eval (a, boolOr.eval (b, c))
  cases a <;> cases b <;> rfl

theorem bool_or_false_guarded : GuardedEq Ty.bool.guard
    (Expr.comp boolOr (.pair (.id _) (.bool _ false))).castInput (Expr.id .bool).castInput := by
  apply guarded_compile_eq
  intro b
  change boolOr.eval (b, false) = b
  cases b <;> rfl

def naturalAdd : Expr (.prod .nat .nat) .nat :=
  .recNat (.second .nat .nat) (.comp .succ (.comp (.second .nat .nat) (.second _ _)))
    (.first .nat .nat)

theorem naturalAdd_eval (n m : Nat) : naturalAdd.eval (n, m) = n + m := by
  change Nat.rec m (fun _ total => total.succ) n = n + m
  induction n with
  | zero => exact (Nat.zero_add m).symm
  | succ n ih =>
      change (Nat.rec (motive := fun _ => Nat) m (fun _ total => total.succ) n).succ = n.succ + m
      rw [ih, Nat.succ_add]

theorem natural_add_zero_guarded : GuardedEq Ty.nat.guard
    (Expr.comp naturalAdd (.pair (.id _) (.zero _))).castInput (Expr.id .nat).castInput := by
  apply guarded_compile_eq
  intro n
  change naturalAdd.eval (n, 0) = n
  rw [naturalAdd_eval, Nat.add_zero]

def naturalListLength : Expr (.list .nat) .nat :=
  .recList (.zero _) (.comp .succ (.comp (.second _ .nat) (.second _ _))) (.id _)

theorem naturalListLength_eval (xs : List Nat) : naturalListLength.eval xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
      change (naturalListLength.eval t).succ = t.length.succ
      rw [ih]

theorem list_length_cons_guarded : GuardedEq (Ty.prod .nat (.list .nat)).guard
    (Expr.comp naturalListLength (.cons (.first _ _) (.second _ _))).castInput
    (Expr.comp .succ (Expr.comp naturalListLength (.second .nat (.list .nat)))).castInput := by
  apply guarded_compile_eq
  rintro ⟨h, t⟩
  change naturalListLength.eval (h :: t) = (naturalListLength.eval t).succ
  rw [naturalListLength_eval, naturalListLength_eval]
  rfl

end Hstar.GuardedExport.Examples
