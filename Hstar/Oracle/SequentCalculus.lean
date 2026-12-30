module

public import Hstar.Oracle.SequentLanguage
import Hstar.Oracle.QueryTranslation
import Hstar.Oracle.SequentFormation
import Hstar.Oracle.SequentInduction

/-! # Sixteen Horn clauses over any program algebra
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Sequent
open Shallow
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "tl" => (Basis.tl B)
local notation "I" => (Basis.i B)
local notation "unit" => trivialQ U
local notation "fail" => absurdQ U
local notation "pack" => repack U
local notation "Q" => Cell U

open Power (Ctx Pred)

variable {d : Cell U} {r : Cell U → Cell U → Prop} {f : U}

class Linear (l : Layout) : Prop where
  step : ∀ n, n = l.atom ∨ ∃ k, n = l.bind k

theorem ranked : Linear .ranked where
  step n := by
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m,rfl⟩

structure Rules (r : Q → Q → Prop) (f : U) (d : Q) : Prop
    extends Logic r, Constructors r d where
  total : Total r d f
  collect : Collection r d

inductive Derive (f : U) (d : Q) : Q → Q → Prop where
  | refl (p) : Derive f d p p
  | trans {p q t} : Derive f d p q → Derive f d q t → Derive f d p t
  | pull {p q} : Derive f d p q → ∀ x, Derive f d (p.pull x) (q.pull x)
  | left (p q : Q) : Derive f d (p.meet q) p
  | right (p q : Q) : Derive f d (p.meet q) q
  | pair {p q t} : Derive f d p q → Derive f d p t → Derive f d p (q.meet t)
  | intro (p : Q) (n x) : Derive f d ((p.pull tl).meet (challenge n x)) fail →
      Derive f d p ⟨(layout U).bind n, x⟩
  | elim (p : Q) (n x) : Derive f d p ⟨(layout U).bind n, x⟩ →
      Derive f d ((p.pull tl).meet (challenge n x)) fail
  | equation (x) : Derive f d (Cell.neg (Cell.neg ⟨(layout U).atom,x⟩)) ⟨(layout U).atom,x⟩
  | identity (p x) : Derive f d p (Cell.eq x x)
  | replace (p : Q) :
      Derive f d ((Cell.eq (fst U) (snd U)).meet (p.pull (keep (snd U)))) (p.pull (keep (fst U)))
  | seed : Derive f d unit (d.pull (B).zeroT)
  | next : Derive f d d (d.pull (B).inr)
  | cases (p q : Q) : Derive f d p (q.pull (start U)) →
      Derive f d (extend d p) (q.pull (advance U)) → Derive f d p (bound d q)
  | total : Derive f d (step d f) (bound d (test I))
  | collect (q p : Q) : Derive f d ((agreement d q).pull pack) (p.pull tl) →
      Derive f d unit p

theorem rules (f : U) (d : Q) [Linear (layout U)] : Rules (Derive f d) f d where
  refl := Derive.refl
  trans := Derive.trans
  pull := Derive.pull
  left := Derive.left
  right := Derive.right
  pair := Derive.pair
  fresh p n f := ⟨Derive.elim p n f,Derive.intro p n f⟩
  equation := Derive.equation
  other n := (Linear.step n).imp_right Or.inl
  identity := Derive.identity
  replace := Derive.replace
  seed := Derive.seed
  next := Derive.next
  cases := Derive.cases
  total := Derive.total
  collect q p := Derive.collect q p

theorem Derive.least {p q : Q} (a : Derive f d p q) (c : Rules r f d) : r p q := by
  induction a with
  | refl => exact c.refl _
  | trans _ _ i j => exact c.trans i j
  | pull _ x i => exact c.pull i x
  | left => exact c.left _ _
  | right => exact c.right _ _
  | pair _ _ i j => exact c.pair i j
  | intro _ _ _ _ i => exact (c.fresh _ _ _).mpr i
  | elim _ _ _ _ i => exact (c.fresh _ _ _).mp i
  | equation => exact c.equation _
  | identity => exact c.identity _ _
  | replace => exact c.replace _
  | seed => exact c.seed
  | next => exact c.next
  | cases _ _ _ _ i j => exact c.cases _ _ i j
  | total => exact c.total
  | collect q _ _ i => exact c.collect q _ i

local notation "L" => language d

theorem Rules.hilbert (h : Recursion B) (c : Rules r h.prev d)
    {Γ : Ctx} {q : Q} (a : Proof L h.fold Unrestricted Γ q) : r (context d Γ) q := by
  have i := c.inducts h c.cases c.total
  exact c.translate h (c.forms h c.toConstructors i c.collect) i (fun _ => c.collect _) a

theorem Rules.full (h : Recursion B) (c : Rules r h.prev d)
    {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    r (context d Γ) ((L).translate p) :=
  c.hilbert h ((L).full h.iter a)

theorem full [Linear (layout U)] (h : Recursion B) (d : Q)
    {Γ : Ctx} {p : Pred Γ} (a : Power.Deriv .full p) :
    Derive h.prev d (context d Γ) ((language d).translate p) :=
  (rules h.prev d).full h a

end Hstar.Observation.Completion.Reflection.Sequent
