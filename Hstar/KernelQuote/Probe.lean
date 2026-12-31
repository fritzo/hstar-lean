module

public import Hstar.Oracle.SpineSK
public import Hstar.QuotedTree

/-! # An executable separating context for every pair of different quotes -/

@[expose] public section
namespace Hstar.KernelQuote

open Development
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "R" => (Term.k ▹ Term.identity)
local notation "Q" => Term.quoteTree

/-- One list of arguments can force any requested pair of outputs. -/
def Apart (x y : Term) := ∀ a b : Term, ∃ p, Reduces (spine x p) a ∧ Reduces (spine y p) b

def body : Expr (Option (Option (Option (Option Empty)))) :=
  .app (.app (.var none) (.var (some (some (some none))))) (.var (some (some none)))

theorem node_step (x y z f : Term) :
    Reduces (Term.quotedNode ▹ x ▹ y ▹ z ▹ f) (f ▹ x ▹ y) :=
  ((Expr.abstract_apply_three body.abstract x y z).app_left f).trans
    (Expr.abstract_apply body (Expr.extend (Expr.extend (Expr.extend Empty.elim x) y) z) f)

theorem skip (x y b : Term) : Reduces (K ▹ (K ▹ b) ▹ x ▹ y) b :=
  .head (.app_left (.k _ _) _) (.single (.k _ _))

theorem left (x y : Term) : Reduces (Term.quotedNode ▹ x ▹ y ▹ K ▹ K) x :=
  (node_step ..).trans (.single (.k _ _))

theorem right (x y : Term) : Reduces (Term.quotedNode ▹ x ▹ y ▹ K ▹ R) y :=
  (node_step ..).trans (.head (.app_left (.k _ _) _) (identity_apply _))

/-- Supply the same arguments to both programs, stopping at the first different tag. -/
def route (a b : Term) : QuotedTree → QuotedTree → List Term
  | .leaf, _ => [a,K ▹ (K ▹ b)]
  | .node .., .leaf => [b,K ▹ (K ▹ a)]
  | .node x y, .node u v =>
    if x = u then K :: R :: route a b y v else K :: K :: route a b x u

theorem separate {t u : QuotedTree} (h : t ≠ u) (a b : Term) :
    Reduces (spine (Q t) (route a b t u)) a ∧ Reduces (spine (Q u) (route a b t u)) b := by
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => exact (h rfl).elim
    | node x y => exact ⟨.single (.k _ _),(node_step ..).trans (skip ..)⟩
  | node x y ih jh =>
    cases u with
    | leaf => exact ⟨(node_step ..).trans (skip ..),.single (.k _ _)⟩
    | node u v =>
      rw [route]
      split
      · next i =>
        have e := jh (show y ≠ v by rintro rfl; exact h (by rw [i]))
        exact ⟨(spine_le (right (Q x) (Q y)) _).trans e.1,
          (spine_le (right (Q u) (Q v)) _).trans e.2⟩
      next i =>
        have e := ih i
        exact ⟨(spine_le (left (Q x) (Q y)) _).trans e.1,
          (spine_le (left (Q u) (Q v)) _).trans e.2⟩

end Hstar.KernelQuote
