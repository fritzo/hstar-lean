module

public import Hstar.Oracle.FlatShape
public import Hstar.Oracle.SequentEquality

/-! # Recovering classical sequent logic without any labels in the rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
variable {U : Type} [Frame U]
local notation "B" => Sequent.basis U
local notation "hd" => Shallow.Basis.hd (Sequent.basis U)
local notation "tl" => Shallow.Basis.tl (Sequent.basis U)
local notation "comp" => Shallow.Basis.dot (Sequent.basis U)
local notation "Q" => Cell (Bare U)
local notation "conj" => Shallow.Basis.push (Sequent.basis U)
local notation "atom" => Shallow.Basis.atom (Sequent.basis U)
local notation "deny" => Shallow.Basis.all (Sequent.basis U)
local notation "pack" => repack U

def failure (U : Type) [Frame U] :=
  let b := basis U
  b.atom (b.ap b.k b.bot) (b.ap b.k b.top)

local notation "fail" => failure U

/-- Every premise and conclusion mentions only programs. -/
structure Steps (r : U → U → Prop) : Prop where
  test : ∀ x y, r (atom x y) (atom x y)
  trans : ∀ {p q t}, r p q → r q t → r p t
  pull : ∀ {p q}, r p q → ∀ x, r (comp p x) (comp q x)
  left : ∀ {p q}, r p p → r q q → r (conj p q) p
  right : ∀ {p q}, r p p → r q q → r (conj p q) q
  meet : ∀ {p q t}, r p q → r p t → r p (conj q t)
  freshOn : ∀ {p q}, r p p → r q q → ( r p (deny q) ↔ r (conj (comp p tl) (comp q pack)) fail)
  form : ∀ {q}, r q q → r (deny q) (deny q)
  stable : ∀ {q}, r q q → r (negative (negative q)) q
  identity : ∀ {p}, r p p → ∀ x, r p (atom x x)
  replace : ∀ {p}, r p p → r (conj (atom (fst U) (Sequent.snd U))
    (comp p (keep (Sequent.snd U)))) (comp p (keep (fst U)))

/-- The earlier presentation also gives adjunction without formation premises. -/
structure Rules (r : U → U → Prop) : Prop extends Steps r where
  fresh : ∀ p q, r p (deny q) ↔ r (conj (comp p tl) (comp q pack)) fail

def entail (r : U → U → Prop) (p q : Q) := r (erase p) (erase q)

variable {r : U → U → Prop} (c : Steps r)

namespace Steps
include c

theorem formed (a : Shape) (f : U) : r (emit a f) (emit a f) := by
  induction a generalizing f with
  | test => exact c.test _ _
  | reject _ ih => exact c.form (ih _)
  | both _ _ l g => exact c.meet (c.left (l _) (g _)) (c.right (l _) (g _))

theorem reflexive (p : Q) : r (erase p) (erase p) := c.formed _ _

theorem binder (p : Q) (a : Shape) (f : U) :
    entail r p (⟨Shape.reject a,f⟩ : Q) ↔
    entail r ((p.pull tl).meet (challenge a f : Q)) (absurdQ (Bare U)) := by
  let x := (B).sub (comp f tl) hd
  have e : comp x pack = x := by
    rw [show x = (B).sub (comp f tl) hd from rfl,repack,(B).distribute,(B).assoc,
      (B).tl_push,(B).hd_push]
  erw [entail,entail,erase_meet,erase_pull (U := U) p tl]
  change r _ (deny (emit a x)) ↔ r (conj _ (emit a x)) (erase _)
  have z : erase (absurdQ (Bare U)) = fail := erase_eq (U := U) _ _
  rw [c.freshOn (c.reflexive p) (c.formed a x),emit_pull,e,z]

theorem logic : Logic (entail r) where
  refl := c.reflexive
  trans i j := c.trans i j
  pull {p q} h t := by
    change entail r (p.pull (show U from t)) (q.pull (show U from t))
    erw [entail,erase_pull (U := U) p t,erase_pull (U := U) q t]
    exact c.pull h _
  left p q := by
    rw [entail,erase_meet]
    exact c.left (c.reflexive p) (c.reflexive q)
  right p q := by
    rw [entail,erase_meet]
    exact c.right (c.reflexive p) (c.reflexive q)
  pair a b := by rw [entail,erase_meet]; exact c.meet a b
  fresh := c.binder
  equation f := by rw [entail,erase_neg,erase_neg]; exact c.stable (c.reflexive _)
  other _ := Or.inr (Or.inr (fun _ => by
    rw [entail,erase_neg,erase_neg]
    exact c.stable (c.reflexive _)))
  identity p x := by
    rw [entail]
    exact (erase_eq (U := U) x x).symm ▸ c.identity (c.reflexive p) x
  replace p := by
    rw [entail,erase_meet]
    change r (conj (erase (Cell.eq (fst U) (Sequent.snd U) : Q))
      (erase (p.pull (keep (Sequent.snd U))))) (erase (p.pull (keep (fst U))))
    erw [erase_eq (U := U) (fst U) (Sequent.snd U),
      erase_pull (U := U) p (keep (Sequent.snd U)),
      erase_pull (U := U) p (keep (fst U))]
    exact c.replace (c.reflexive p)

end Steps

theorem Rules.logic (d : Rules r) : Logic (entail r) := d.toSteps.logic

end Flat

end Hstar.Observation.Completion.Reflection
