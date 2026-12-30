module

public import Hstar.Oracle.BoardRules
public import Hstar.Oracle.FiniteSpine

/-! # Elimination of the external rank indices
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open Shallow.Basis (concrete)
open DataTerms (value curry)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

variable {a : Alphabet}
local notation "U" => Program a
local notation "B" => Sequent.basis (Program a)
local notation "Q" => Cell (Program a)

theorem conj (p q : Q) : Conj (send p) (send q) (send (p.meet q)) :=
  ⟨_,blend a p.rank q.rank,rfl⟩

theorem implies (p q : Q) : Arrow (send p) (send q) (send (arrow p q)) :=
  ⟨_,conj p q.neg,rfl⟩

theorem binds (d p : Q) : Bound (send d) (send p) (send (bound d p)) :=
  ⟨_,implies (d.pull (B).hd) p,rfl⟩

theorem agreementRule (d p : Q) : Agree (send d) (send p) (send (agreement d p)) := by
  let x := Sequent.test (B).hd
  let y := p.pull ((B).lift (B).tl)
  exact ⟨_,implies x y,_,implies y x,_,conj _ _,binds d _⟩

theorem compileUsing {facts : Program a → Program a → Prop}
    {test : Entry a → Entry a → Prop}
    (init : ∀ {x y}, Initial x y → WithAgreement test facts x y)
    (collect : ∀ q p : Q, WithAgreement test facts
      ((send (agreement (guardCell a) q)).pull (repack U)).key ((send p).pull (B).tl).key →
      WithAgreement test facts (send (trivialQ U)).key (send p).key)
    {p q : Q} (d : Proves a p q) :
    WithAgreement test facts (send p).key (send q).key := by
  induction d with
  | refl => exact .refl _ (good _)
  | trans _ _ i j => exact .trans i j
  | @pull p q _ x i => exact .pull (good p) (good q) i x
  | left p q => exact .left (good p) (good q) (conj p q)
  | right p q => exact .right (good p) (good q) (conj p q)
  | @pair p q t _ _ i j => exact .pair (good p) (good q) (good t) (conj q t) i j
  | intro p n x _ i =>
    exact .intro (good p) (level a n) (conj (p.pull (B).tl) (challenge n x)) i
  | elim p n x _ i =>
    exact .elim (good p) (level a n) (conj (p.pull (B).tl) (challenge n x)) i
  | equation x => exact .equation x
  | identity p x => exact .identity (good p) x
  | replace p =>
    exact .replace (good p) (conj _ (p.pull (keep (Sequent.snd U))))
  | seed => exact .seed
  | next => exact .next
  | cases p q _ _ i j =>
    exact .cases (good p) (good q) (conj ((guardCell a).pull (B).hd) (p.pull (B).tl))
      (binds _ q) i j
  | total => exact init .total
  | collect q p _ i => exact collect q p i

theorem compileWith {facts : Program a → Program a → Prop}
    (init : ∀ {x y}, Initial x y → Closure facts x y) {p q : Q} (d : Proves a p q) :
    Closure facts (send p).key (send q).key :=
  compileUsing init (fun u v i => .collect (good u) (good v) (agreementRule _ u) i) d

theorem compile {p q : Q} (d : Proves a p q) : Entails p q :=
  compileWith (fun b => .given b) d

open Power (Ctx Pred)

theorem full (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Infer (send (context (guardCell a) Γ)).key (send (output a p)).key :=
  compile (Finite.full a d)

end Hstar.Observation.Completion.Reflection.Board
