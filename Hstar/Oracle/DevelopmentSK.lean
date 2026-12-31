module

public import Hstar.Oracle.ParallelSK
public import Hstar.Algebra

/-! # Cofinality of complete developments and a free combinatory algebra -/

@[expose] public section
namespace Hstar
namespace Development
local infixl:70 " ▹ " => Term.app
local notation "S" => Term.s
local notation "K" => Term.k
local notation "J" => Term.j
variable {x y z f g h f' g' x' : Term}

def stage (x : Term) : Nat → Term
  | 0 => x
  | n+1 => develop (stage x n)

theorem stage_step (x : Term) (n : Nat) : stage (develop x) n = stage x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg develop ih

theorem plus (x : Term) (n m : Nat) : Reduces (stage x n) (stage x (n+m)) := by
  induction m with
  | zero => exact .refl
  | succ m ih => exact ih.trans (advance _)

theorem path (x : Term) (n : Nat) : Reduces x (stage x n) := by
  simpa only [Nat.zero_add,stage] using plus x 0 n

theorem Par.stage_mono (i : Par x y) (n : Nat) : Par (stage x n) (stage y n) := by
  induction n with
  | zero => exact i
  | succ n ih => exact ih.mono

theorem cofinal (i : Reduces x y) : ∃ n, Reduces y (stage x n) := by
  induction i using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.refl⟩
  | head h _ ih =>
    obtain ⟨n,l⟩ := ih
    exact ⟨n+1,l.trans (stage_step _ n ▸ ((Par.of_step h).triangle.stage_mono n).reduces)⟩

theorem confluence (i : Reduces x y) (j : Reduces x z) : ∃ w, Reduces y w ∧ Reduces z w := by
  obtain ⟨n,a⟩ := cofinal i
  obtain ⟨m,b⟩ := cofinal j
  exact ⟨stage x (n+m),a.trans (plus ..),b.trans (by rw [Nat.add_comm]; exact plus ..)⟩

def same : Setoid Term where
  r x y := ∃ t, Reduces x t ∧ Reduces y t
  iseqv := by
    constructor
    · exact fun x => ⟨x,.refl,.refl⟩
    · rintro _ _ ⟨t,a,b⟩; exact ⟨t,b,a⟩
    rintro _ _ _ ⟨x,a,b⟩ ⟨y,c,d⟩
    obtain ⟨t,e,f⟩ := confluence b c
    exact ⟨t,a.trans e,d.trans f⟩

abbrev Free := Quotient same
def put (x : Term) : Free := Quotient.mk same x

theorem of_path (h : Reduces x y) : put x = put y := @Quotient.sound _ same _ _ ⟨y,h,.refl⟩

def apply (x y : Free) : Free := Quotient.liftOn₂ x y (fun a b => put (a ▹ b)) (by
  rintro _ _ _ _ ⟨f,i,j⟩ ⟨g,k,l⟩
  exact @Quotient.sound _ same _ _ ⟨f ▹ g,i.app k,j.app l⟩)

instance freeAlgebra : CombinatoryAlgebra Free where
  app := apply
  s := put S
  k := put K
  j := put J
  app_s f g x := Quotient.inductionOn₃ f g x fun a b c =>
    of_path (.single (.s a b c))
  app_k x y := Quotient.inductionOn₂ x y fun a b => of_path (.single (.k a b))

theorem value (x : Term) : (Algebra.denote x : Free) = put x := by
  induction x with
  | s | k | j => rfl
  | app _ _ i j => rw [Algebra.denote,i,j]; rfl

end Development
end Hstar
