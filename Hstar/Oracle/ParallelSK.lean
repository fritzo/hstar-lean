module

public import Hstar.Reduction

/-! # Parallel development of the S and K redexes of a finite program

The symbol J is inert for this relation. No join equation is used.
-/

@[expose] public section
namespace Hstar
namespace Development
local infixl:70 " ▹ " => Term.app
local notation "S" => Term.s
local notation "K" => Term.k
local notation "J" => Term.j
variable {x y z f g h f' g' x' : Term}

def develop : Term → Term
  | K ▹ x ▹ _ => develop x
  | S ▹ f ▹ g ▹ x => develop f ▹ develop x ▹ (develop g ▹ develop x)
  | f ▹ x => develop f ▹ develop x
  | t => t

inductive Par : Term → Term → Prop
  | symS : Par S S
  | symK : Par K K
  | symJ : Par J J
  | app {f f' x x' : Term} : Par f f' → Par x x' → Par (f ▹ x) (f' ▹ x')
  | erase {x x' : Term} (y : Term) : Par x x' → Par (K ▹ x ▹ y) x'
  | subst {f f' g g' x x' : Term} : Par f f' → Par g g' → Par x x' →
      Par (S ▹ f ▹ g ▹ x) (f' ▹ x' ▹ (g' ▹ x'))

namespace Par

theorem refl (x) : Par x x := by
  induction x with
  | s => exact .symS
  | k => exact .symK
  | j => exact .symJ
  | app _ _ i j => exact .app i j

theorem of_step (i : Step x y) : Par x y := by
  induction i with
  | s => exact .subst (refl _) (refl _) (refl _)
  | k => exact .erase _ (refl _)
  | app_left _ _ ih => exact .app ih (refl _)
  | app_right _ _ ih => exact .app (refl _) ih

theorem reduces (i : Par x y) : Reduces x y := by
  induction i with
  | symS | symJ | symK => exact .refl
  | app _ _ l r => exact Reduces.app l r
  | erase _ _ h => exact .head (.k ..) h
  | subst _ _ _ a b c => exact .head (.s ..) ((a.app c).app (b.app c))

theorem app_triangle (i : Par f f') (a : Par f' (develop f)) (b : Par x' (develop x)) :
    Par (f' ▹ x') (develop (f ▹ x)) := by
  rw [develop.eq_def]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Term.app.inj h
    cases i with
    | app l _ =>
      cases l
      cases a with
      | app _ j => exact .erase _ j
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Term.app.inj h
    cases i with
    | app l _ =>
      cases l with
      | app k _ =>
        cases k
        cases a with
        | app p q =>
          cases p with
          | app _ r => exact .subst r q b
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Term.app.inj h
    exact .app a b
  · rename_i h
    exact (h f x rfl).elim

theorem triangle (i : Par x y) : Par y (develop x) := by
  induction i with
  | symS => exact .symS
  | symK => exact .symK
  | symJ => exact .symJ
  | app h _ l r => exact app_triangle h l r
  | erase _ _ h => exact h
  | subst _ _ _ a b c => exact .app (.app a c) (.app b c)

theorem mono (i : Par x y) : Par (develop x) (develop y) := i.triangle.triangle

end Par

theorem advance (x : Term) : Reduces x (develop x) := (Par.refl x).triangle.reduces

end Development
end Hstar
