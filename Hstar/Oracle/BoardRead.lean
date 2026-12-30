module

public import Hstar.Oracle.FiniteSemantics
public import Hstar.Oracle.BoardRules
import Hstar.Oracle.BoardCompile

/-! # Exact recovery of every sequent from binary inference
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
local notation "Q" => Cell (Program a)

variable {r : Cell (Program a) → Cell (Program a) → Prop}

def View (r : Q → Q → Prop) (x y : U) :=
  ∃ p q : Q, x = (send p).key ∧ y = (send q).key ∧ r p q

theorem view {p q : Q} (d : r p q) : View r (send p).key (send q).key :=
  ⟨p,q,rfl,rfl,d⟩

theorem View.read (h : a.Valid) {p q : Q} (d : View r (send p).key (send q).key) :
    r p q := by
  obtain ⟨u,v,x,y,b⟩ := d
  rwa [key_injective h x,key_injective h y]

theorem WithAgreement.read (h : a.Valid) {facts : U → U → Prop}
    {test : Entry a → Entry a → Prop}
    (rules : Rules r (code a a.prev) (guardCell a)) (init : ∀ {x y}, facts x y → View r x y)
    (collect : ∀ (q p : Q) {v}, test (send q) v →
      View r (v.pull (repack U)).key ((send p).pull (Sequent.basis U).tl).key →
      r (trivialQ U) p)
    {x y : U} (d : WithAgreement test facts x y) : View r x y := by
  induction d with
  | refl _ e =>
    obtain ⟨p,rfl⟩ := Entry.read e
    exact view (rules.refl p)
  | trans _ _ i j =>
    obtain ⟨p,q,rfl,rfl,m⟩ := i
    obtain ⟨t,u,e,rfl,n⟩ := j
    obtain rfl := key_injective h e
    exact view (rules.trans m n)
  | pull e f _ x i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    exact view (rules.pull (i.read h) x)
  | left e f c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (rules.left p q)
  | right e f c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (rules.right p q)
  | pair e f g c _ _ i j =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain ⟨t,rfl⟩ := Entry.read g
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (rules.pair (i.read h) (j.read h))
  | @intro _ _ _ x e f c _ i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨n,rfl⟩ := f.read
    rw [send_pull,demand_at,conj_iff h] at c
    obtain rfl := c
    exact view ((rules.fresh p n x).mpr (i.read h))
  | @elim _ _ _ x e f c _ i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨n,rfl⟩ := f.read
    rw [send_pull,demand_at,conj_iff h] at c
    obtain rfl := c
    rw [succ_at] at i
    exact view ((rules.fresh p n x).mp (i.read h))
  | equation x => exact view (rules.equation x)
  | identity e x =>
    obtain ⟨p,rfl⟩ := Entry.read e
    exact view (rules.identity p x)
  | replace e c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    rw [send_pull,conj_iff h] at c
    obtain rfl := c
    exact view (rules.replace p)
  | seed => exact view rules.seed
  | next => exact view rules.next
  | cases e f c b _ _ i j =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    rw [send_pull,send_pull,conj_iff h] at c
    obtain rfl := c
    obtain rfl := (bound_iff h _ _ _).mp b
    rw [send_pull] at i j
    exact view (rules.cases p q (i.read h) (j.read h))
  | given b => exact init b
  | collect e f c _ i =>
    obtain ⟨q,rfl⟩ := Entry.read e
    obtain ⟨p,rfl⟩ := Entry.read f
    exact view (collect q p c i)

theorem Closure.read (h : a.Valid) {facts : U → U → Prop}
    (rules : Rules r (code a a.prev) (guardCell a)) (init : ∀ {x y}, facts x y → View r x y)
    {x y : U} (d : Closure facts x y) : View r x y := by
  refine WithAgreement.read h rules (fun b => init b) ?_ d
  intro q p v c i
  obtain rfl := (agree_iff h _ _ _).mp c
  rw [send_pull,send_pull] at i
  exact rules.collect q p (i.read h)

theorem Infer.read (h : a.Valid) {x y : U} (d : Infer x y) : View (Proves a) x y := by
  apply Closure.read h (Sequent.rules _ _) _ d
  intro u v g
  cases g with
  | total => exact view (r := Proves a) .total

theorem exact_iff (h : a.Valid) (p q : Q) : Entails p q ↔ Proves a p q :=
  ⟨fun d => (Infer.read h d).read h,compile⟩

theorem sound (h : a.Valid) {p q : Q} (d : Entails p q) : Finite.Implies h p q :=
  Finite.sound h ((exact_iff h p q).mp d)

theorem consistency (h : a.Valid) :
    ¬ Entails (trivialQ (Program a)) (absurdQ (Program a)) :=
  fun d => Finite.consistent h ((exact_iff h _ _).mp d)

end Hstar.Observation.Completion.Reflection.Board
