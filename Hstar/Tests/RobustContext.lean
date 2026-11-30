module

public import Hstar.Bohm.StrictCallbacks

/-! Checked instances of the finite robust-context characterization. -/

@[expose] public section

namespace Hstar.RobustContextExamples

def ident {n : Nat} : Bohm n := .lam (.head 0 .nil)

def duplicate {n : Nat} : Bohm n :=
  .lam (.head 0 (.cons (.head 0 .nil) .nil))

/-- The context consisting of the hole alone. -/
def bare : Bohm 1 := .head 0 .nil

/-- `λf. v f`. -/
def box : Bohm 1 := .lam (.head 1 (.cons (.head 0 .nil) .nil))

/-- `λf. v (K f) (f BOT)`, where `K f = λz. f`. -/
def rigidPair : Bohm 1 := .lam (.head 1
  (.cons (.kon (.head 0 .nil)) (.cons (.head 0 (.cons .bot .nil)) .nil)))

/-- `λf. v (λx. x x) f`. -/
def unsafeDuplicate : Bohm 1 := .lam (.head 1
  (.cons duplicate (.cons (.head 0 .nil) .nil)))

/-- `λy. (v I y | v y I)`, where `I = λz. z`. -/
def sharedJoin : Bohm 1 := .lam (.join
  (.head 1 (.cons ident (.cons (.head 0 .nil) .nil)))
  (.head 1 (.cons (.head 0 .nil) (.cons ident .nil))))

/-- `λy. (v I | v I y)`. -/
def unsafeJoin : Bohm 1 := .lam (.join
  (.head 1 (.cons ident .nil))
  (.head 1 (.cons ident (.cons (.head 0 .nil) .nil))))

/-- Rigidity may come from one summand inside an argument. -/
def joinedArgument : Bohm 1 := .lam (.head 1
  (.cons (.join (.head 0 (.cons .bot .nil)) ident) .nil))

/-- Trailing arguments do not rescue a failed earlier position. -/
def unsafeExtraArguments : Bohm 1 := .lam (.head 1
  (.cons ident (.cons (.head 0 .nil) (.cons ident .nil))))

/-- An ignored binder before a locally bound head is not rigid. -/
def unsafeIgnoredBinder : Bohm 1 := .lam (.head 1 (.cons (.kon ident) .nil))

theorem bare_robust : bare.Robust := bare.robustArgs_sound (by decide) (by decide)

theorem box_robust : box.Robust := box.robustArgs_sound (by decide) (by decide)

theorem rigidPair_robust : rigidPair.Robust :=
  rigidPair.robustArgs_sound (by decide) (by decide)

theorem unsafeDuplicate_not_robust : ¬ unsafeDuplicate.Robust :=
  (unsafeDuplicate.robustArgs_false_iff (by decide) (by decide)).mp (by decide)

theorem sharedJoin_robust : sharedJoin.Robust :=
  sharedJoin.robustArgs_sound (by decide) (by decide)

theorem unsafeJoin_not_robust : ¬ unsafeJoin.Robust :=
  (unsafeJoin.robustArgs_false_iff (by decide) (by decide)).mp (by decide)

theorem joinedArgument_robust : joinedArgument.Robust :=
  joinedArgument.robustArgs_sound (by decide) (by decide)

theorem unsafeExtraArguments_not_robust : ¬ unsafeExtraArguments.Robust :=
  (unsafeExtraArguments.robustArgs_false_iff (by decide) (by decide)).mp (by decide)

theorem unsafeIgnoredBinder_not_robust : ¬ unsafeIgnoredBinder.Robust :=
  (unsafeIgnoredBinder.robustArgs_false_iff (by decide) (by decide)).mp (by decide)

theorem bottom_not_robust : ¬ (Bohm.bot : Bohm 1).Robust :=
  ((Bohm.bot : Bohm 1).robustArgs_false_iff (by decide) (by decide)).mp (by decide)

/-- Allowing TOP inside arguments requires extending the rigidity test. -/
def topArgument : Bohm 1 := .head 0 (.cons .top .nil)

theorem topArgument_robust : topArgument.Robust := by
  intro w hw
  obtain ⟨position, hp⟩ := Observation.Behavior.exists_headPosition hw
  simp only [Bohm.fill, topArgument, Bohm.denote_head_values, BohmArgs.values,
    Bohm.denote_top, Fin.cases_zero]
  apply hp
  cases position with
  | zero => exact Or.inr rfl
  | succ position => exact Or.inl (by simp)

theorem topArgument_rejected : topArgument.topFree = false ∧ topArgument.robustArgs = false :=
  ⟨by decide, by decide⟩

/-- The strictness/single-occurrence theorem applies directly to the
shared-join example, without supplying a callback-grammar certificate. -/
theorem sharedJoin_original_hypotheses :
    sharedJoin.topFree = true ∧ sharedJoin.holeLinear 0 = true ∧
      sharedJoin.fill ⊥ = ⊥ := by
  refine ⟨by decide, by decide, ?_⟩
  change sharedJoin.denote (Fin.cases ⊥ Fin.elim0) = ⊥
  apply Observation.Behavior.headKilled_sound sharedJoin.weight sharedJoin
    (Fin.cases true Fin.elim0) (by decide) _
  intro i _
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  rfl

end Hstar.RobustContextExamples
