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


def View (x y : U) := ∃ p q : Q, x = (send p).key ∧ y = (send q).key ∧ Proves a p q

theorem view {p q : Q} (d : Proves a p q) : View (send p).key (send q).key :=
  ⟨p,q,rfl,rfl,d⟩

theorem View.read (h : a.Valid) {p q : Q} (d : View (send p).key (send q).key) :
    Proves a p q := by
  obtain ⟨u,v,x,y,b⟩ := d
  rwa [key_injective h x,key_injective h y]

theorem Infer.read (h : a.Valid) {x y : U} (d : Infer x y) : View x y := by
  induction d with
  | refl _ e =>
    obtain ⟨p,rfl⟩ := Entry.read e
    exact view (.refl p)
  | trans _ _ i j =>
    obtain ⟨p,q,rfl,rfl,m⟩ := i
    obtain ⟨t,u,e,rfl,n⟩ := j
    obtain rfl := key_injective h e
    exact view (.trans m n)
  | pull e f _ x i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    exact view (.pull (i.read h) x)
  | left e f c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (.left p q)
  | right e f c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (.right p q)
  | pair e f g c _ _ i j =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    obtain ⟨t,rfl⟩ := Entry.read g
    obtain rfl := (conj_iff h _ _ _).mp c
    exact view (.pair (i.read h) (j.read h))
  | @intro _ _ _ x e f c _ i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨n,rfl⟩ := f.read
    rw [send_pull,demand_at,conj_iff h] at c
    obtain rfl := c
    exact view (.intro p n x (i.read h))
  | @elim _ _ _ x e f c _ i =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨n,rfl⟩ := f.read
    rw [send_pull,demand_at,conj_iff h] at c
    obtain rfl := c
    rw [succ_at] at i
    exact view (.elim p n x (i.read h))
  | equation x => exact view (.equation x)
  | identity e x =>
    obtain ⟨p,rfl⟩ := Entry.read e
    exact view (.identity p x)
  | replace e c =>
    obtain ⟨p,rfl⟩ := Entry.read e
    rw [send_pull,conj_iff h] at c
    obtain rfl := c
    exact view (.replace p)
  | seed => exact view (a := a) .seed
  | next => exact view (a := a) .next
  | cases e f c b _ _ i j =>
    obtain ⟨p,rfl⟩ := Entry.read e
    obtain ⟨q,rfl⟩ := Entry.read f
    rw [send_pull,send_pull,conj_iff h] at c
    obtain rfl := c
    obtain rfl := (bound_iff h _ _ _).mp b
    rw [send_pull] at i j
    exact view (.cases p q (i.read h) (j.read h))
  | total => exact view (a := a) .total
  | collect e f c _ i =>
    obtain ⟨q,rfl⟩ := Entry.read e
    obtain ⟨p,rfl⟩ := Entry.read f
    obtain rfl := (agree_iff h _ _ _).mp c
    rw [send_pull,send_pull] at i
    exact view (.collect q p (i.read h))

theorem exact_iff (h : a.Valid) (p q : Q) : Entails p q ↔ Proves a p q :=
  ⟨fun d => (Infer.read h d).read h,compile⟩

theorem sound (h : a.Valid) {p q : Q} (d : Entails p q) : Finite.Implies h p q :=
  Finite.sound h ((exact_iff h p q).mp d)

theorem consistency (h : a.Valid) :
    ¬ Entails (trivialQ (Program a)) (absurdQ (Program a)) :=
  fun d => Finite.consistent h ((exact_iff h _ _).mp d)

end Hstar.Observation.Completion.Reflection.Board
