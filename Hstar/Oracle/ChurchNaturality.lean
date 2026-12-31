module

public import Hstar.Oracle.ChurchNative

/-! # Exact criterion for a Lean polymorphic function to be a constructor tree -/

@[expose] public section
namespace Hstar.DependentSyntax.Church
namespace Folds
variable {n k : Nat} {sig : Signature n} {A B : Type}

theorem fold_initial (t : Part sig k) : fold (initial sig) t = roll t := by
  induction t with
  | symbol => rfl
  | app f x ih jh =>
    simp only [fold,ih,jh]
    rw [roll,roll]

theorem retraction (t : Data sig) : tree (denote t) = t := by
  change fold (initial sig) t = _
  rw [fold_initial,roll]

theorem respects (a : Algebra sig A) (t : Part sig k) :
    Preserves (fun x : Data sig => fold a x) k (roll t) (fold a t) := by
  induction k with
  | zero => rw [roll]; rfl
  | succ k ih =>
    rw [roll]
    intro x
    exact ih (.app t x)

theorem hom (a : Algebra sig A) :
    Hom (initial sig) a (fun x : Data sig => fold a x) :=
  fun i => respects a (.symbol i)

theorem acts {a : Algebra sig A} {b : Algebra sig B} {g : A → B} (h : Hom a b g)
    (t : Part sig k) : Preserves g k (fold a t) (fold b t) := by
  induction t with
  | symbol i => exact h i
  | app f x ih jh =>
    change g (fold a x) = fold b x at jh
    have e := ih (fold a x)
    rw [jh] at e
    exact e

theorem natural (t : Data sig) : Natural (denote t) :=
  fun _ _ _ _ _ h => acts h t

variable {f g : Product sig}

theorem law (i : Natural f) : denote (tree f) = f := by
  funext A a
  exact i (Data sig) A (initial sig) a _ (hom a)

theorem criterion : Natural f ↔ denote (tree f) = f :=
  ⟨law,fun h => h ▸ natural (tree f)⟩

theorem ext (i : Natural f) (j : Natural g) : tree f = tree g ↔ f = g :=
  ⟨fun e => (law i).symm.trans ((congrArg denote e).trans (law j)),congrArg tree⟩

theorem representation (i : Natural f) :
    ∃ t, denote t = f ∧ ∀ y, denote y = f → y = t :=
  ⟨tree f,law i,fun t h => (retraction t).symm.trans (congrArg tree h)⟩

end Folds
end Hstar.DependentSyntax.Church
