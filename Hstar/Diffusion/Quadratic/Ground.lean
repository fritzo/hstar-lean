module

public import Hstar.Diffusion.Quadratic.Free
import Hstar.Diffusion.Quadratic.Confinement

/-!
# Entropy threshold for infinite algebras with finitely many ground equations
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

/-- Congruence closure of equations between closed terms. -/
inductive Congr (R : Finset (Expr A B × Expr A B)) : Expr A B → Expr A B → Prop
  | rule {s t} : (s, t) ∈ R → Congr R s t
  | refl (s) : Congr R s s
  | symm {s t} : Congr R s t → Congr R t s
  | trans {s t u} : Congr R s t → Congr R t u → Congr R s u
  | node (b : B) {s t u v} : Congr R s t → Congr R u v →
      Congr R (.node b s u) (.node b t v)

/-- The equations generate the whole kernel of evaluation. -/
structure Presentation (M : Algebra A B X) where
  rules : Finset (Expr A B × Expr A B)
  onto : Function.Surjective (Expr.eval M)
  exact_eq : ∀ s t, s.eval M = t.eval M ↔ Congr rules s t

namespace Presentation

variable {M : Algebra A B X} (P : Presentation M)

def radius := P.rules.sup fun e => max e.1.leaves e.2.leaves

def outside (x : X) := ∀ t : Expr A B, t.eval M = x → P.radius < t.leaves

private def head (b : B) (x y : X) : Expr A B → Prop
  | .const _ => False
  | .node c s t => c = b ∧ s.eval M = x ∧ t.eval M = y

private theorem large {b : B} {x y : X} (h : P.outside x ∨ P.outside y)
    {t : Expr A B} (ht : head (M := M) b x y t) : P.radius < t.leaves := by
  cases t with
  | const => contradiction
  | node c s t =>
    rw [Expr.leaves]
    change c = b ∧ s.eval M = x ∧ t.eval M = y at ht
    rcases h with hx | hy
    · exact lt_of_lt_of_le (hx s ht.2.1) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (hy t ht.2.2) (Nat.le_add_left _ _)

private theorem invariant (b : B) {x y : X} (h : P.outside x ∨ P.outside y)
    {s t : Expr A B} (he : Congr P.rules s t) :
    head (M := M) b x y s ↔ head (M := M) b x y t := by
  induction he with
  | rule hr =>
    have hm := Finset.le_sup (f := fun e : Expr A B × Expr A B =>
      max e.1.leaves e.2.leaves) hr
    exact iff_of_false (fun hs => (P.large h hs).not_ge (max_le_iff.mp hm).1)
      (fun ht => (P.large h ht).not_ge (max_le_iff.mp hm).2)
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | node _ hs ht _ _ => simp only [head, (P.exact_eq _ _).mpr hs, (P.exact_eq _ _).mpr ht]

private theorem recover (b : B) {x y : X} (h : P.outside x ∨ P.outside y)
    (t : Expr A B) (he : t.eval M = M.op b x y) : head (M := M) b x y t := by
  obtain ⟨s, rfl⟩ := P.onto x
  obtain ⟨u, rfl⟩ := P.onto y
  exact (P.invariant b h ((P.exact_eq t (.node b s u)).mp he)).mpr ⟨rfl, rfl, rfl⟩

private def exterior : Exterior M where
  outside := P.outside
  closed b _ _ h t he := P.large h (P.recover b h t he)
  disjoint b _ _ h a he := P.recover b h (.const a) he
  decode b _ _ h c z w he := by
    obtain ⟨s, rfl⟩ := P.onto z
    obtain ⟨t, rfl⟩ := P.onto w
    exact P.recover b h (.node c s t) he

theorem hasExterior : ∃ E : Exterior M, ∀ x, x ∉ ball M P.radius → E.outside x :=
  ⟨P.exterior, fun _ hx t ht => lt_of_not_ge fun hle => hx ⟨_, hle, ht ▸ t.builds M⟩⟩

include P in
theorem generated : Generated M := by
  intro x
  obtain ⟨t, rfl⟩ := P.onto x
  exact ⟨_, t.builds M⟩

include P in
theorem boundedEntropy_iff [Finite A] [Finite B] [Infinite X]
    (G : Grammar A B) (h : Positive G) :
    BoundedEntropy G M ↔ 2 * G.p < 1 := by
  obtain ⟨x, hx⟩ := (ball_finite M P.radius).exists_notMem
  have ho : P.outside x := fun t ht => lt_of_not_ge fun hle =>
    hx ⟨_, hle, ht ▸ t.builds M⟩
  obtain ⟨t, rfl⟩ := P.onto x
  exact P.exterior.boundedEntropy_iff G h ho (t.builds M)

include P in
theorem tight_iff [Finite A] [Finite B] [Infinite X]
    (G : Grammar A B) (h : Positive G) :
    Tight G M ↔ 2 * G.p ≤ 1 := by
  refine ⟨fun ht => le_of_not_gt fun hp => ?_, tight_of_le G M⟩
  obtain ⟨x, hx⟩ := (ball_finite M P.radius).exists_notMem
  obtain ⟨t, rfl⟩ := P.onto x
  exact P.exterior.not_tight G h hp (fun y hy s hs => lt_of_not_ge fun hle =>
    hy ⟨_, hle, hs ▸ s.builds M⟩) hx (t.builds M) ht

end Presentation

end Hstar.Diffusion.Quadratic
