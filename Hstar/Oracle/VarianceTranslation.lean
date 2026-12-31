module

public import Hstar.Oracle.VarianceData
import Hstar.Oracle.AuditPrograms

/-! # Judgments for actual Lean operations, including length-indexed vectors -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Variance
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
variable {s : Bundle} {x y f g h : Term}

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {e : α → Term} {r : β → Term}
  {t : γ → Term} {F : α → β} {G : β → γ}

/-- Every represented input has a derivation at the represented output. -/
def Computes (s : Bundle) (e : α → Term) (r : β → Term) (f : Term) (F : α → β) :=
  ∀ x, Proves s (.eq (f ▹ e x) (r (F x)))

theorem cons_eq (h : Proves s (.eq f g)) (p : Proves s (.eq x y)) :
    Proves s (.eq (cons f ▹ x) (cons g ▹ y)) :=
  .ap (post_eq (.ap (.refl _) (.ap (.refl _) h))) p

theorem fork_eq (h : Proves s (.eq f g)) (p : Proves s (.eq x y)) :
    Proves s (.eq (fork f x) (fork g y)) :=
  .ap (.ap (.refl _) (.ap (.refl _) (.ap (.refl _) h))) p

variable (d : Direct.equations ⊆ s)
include d

theorem compose_at (f g x : Term) :
    Proves s (.eq ((f ◆ g) ▹ x) (f ▹ (g ▹ x))) := by
  apply Direct.basic d
  apply Delta.red.beta
  rw [Audit.act,Audit.compose]
  rfl

theorem Computes.compose (i : Computes s r t g G) (j : Computes s e r f F) :
    Computes s e t (g ◆ f) (G ∘ F) := fun a =>
  .trans (compose_at d _ _ _) (.trans (.ap (.refl _) (j a)) (i _))

theorem Computes.lists (i : Computes s e r f F) :
    Computes s (list e) (list r) (map f) (List.map F) := by
  intro xs
  induction xs with
  | nil => exact nil d _
  | cons a xs ih => exact .trans (map_cons d _ _ _) (cons_eq (i a) ih)

theorem Computes.vectors (i : Computes s e r f F) (n : Nat) :
    Computes s (vector (n := n) e) (vector r) (map f) (Vector.map F) := by
  intro xs
  rw [vector,vector,Vector.toList_map]
  exact i.lists d _

theorem count (e : α → Term) : Computes s (list e) number length List.length := by
  intro xs
  induction xs with
  | nil => exact nil d _
  | cons a xs ih => exact .trans (length_cons d _ _) (.ap (.refl _) ih)

theorem index {n : Nat} (e : α → Term) (xs : Vector α n) :
    Proves s (.eq (length ▹ vector e xs) (number n)) := by
  have i := count d e xs.toList
  rw [Vector.length_toList] at i
  exact i

theorem reflect_tree : Computes s tree tree mirror Tree.reflect := by
  intro x
  induction x with
  | leaf => exact nil d _
  | fork t u ih jh => exact .trans (mirror_fork d _ _) (fork_eq jh ih)

end Hstar.Observation.Completion.Reflection.Work.Variance
