module

public import Hstar.Oracle.SingleAction
public import Hstar.Oracle.PairInduction
public import Hstar.Oracle.ClassicalTransport
public import Hstar.Oracle.FlatReplay

/-! # One ground sequent and two-variable substitution recover all equality tests
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Single
open Sequent Shallow
open Delta (alphabet code Program red)
open Hstar.Algebra
local notation "B" => Sequent.basis Program
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "atom" => Shallow.Basis.atom B
local notation "sub" => Shallow.Basis.sub B
local notation "ap" => Shallow.Basis.ap B
local notation "K" => Shallow.Basis.k B
local notation "L" => fst Program
local notation "D" => Sequent.snd Program
local notation "Y" => code Term.leastFixedPoint
local notation "G" => code seed

open Flat UnaryHorn
open Flat.Raw (Label assign relation)
open Seeded.Clauses (dot put)
local notation "H" => Expr.const (α := ℕ) Formal.first
local notation "T" => Expr.const (α := ℕ) Formal.second
local notation "v" => Expr.var (α := ℕ)
local notation "deny" => Shallow.Basis.all B
local notation "F" => Flat.failure Program
local notation "pack" => Sequent.repack Program

def key :=
  let a := dot H H
  let b := dot T H
  put (Raw.atom a b) (Raw.atom (Seeded.Clauses.sub T a) (Seeded.Clauses.sub T b))

def start : Clause Unit := ⟨[],(),key⟩

def pull : Clause Unit :=
  ⟨[.fact () (v 0),.fact () (dot key (v 1))],(),dot (v 0) (.app (v 1) (.const seed))⟩

def shared : List Label := [.trans,.left,.right,.meet,.intro,.elim,.fixed]
def logic := start :: pull :: shared.map Rejection.rule
def rules := Leibniz.substitute :: logic

variable {h : Unit → Program → Prop}
local notation "r" => relation h
variable (d : Closed logic h)
include d

theorem fire (l : Label) (e : l ∈ shared) (xs : List Program) :
    (Rejection.rule l).Step h (assign xs) := d _ (.tail _ (.tail _ (List.mem_map_of_mem e))) _

theorem first : Congruent r :=
  d _ (.head _) (assign []) trivial

theorem action (w z : Program) (a : h () z) : h () (comp z w) :=
  all (h := h ()) (e := conj (atom L D) (atom (sub tl L) (sub tl D))) (first d)
    (fun u x i j => d _ (.tail _ (.head _)) (assign [u,x]) ⟨i,j⟩) w z a

theorem pullback {p q : Program} (i : r p q) (a : Program) : r (comp p a) (comp q a) := by
  have j := action d a (conj p q) i
  erw [(B).push_dot p q] at j
  exact j

theorem test (a b : Program) : r (atom a b) (atom a b) := by
  have i := specialize (first d) (fun h => pullback d h) a b (ap K I)
  erw [(Flat.callback red).machine.applyConst,(Flat.callback red).machine.applyConst,
    (B).left,(B).left] at i
  exact i

theorem form {q : Program} (i : r q q) : r (deny q) (deny q) :=
  fire d .intro (by decide) [deny q,q] (fire d .elim (by decide) [q] i)

theorem both {p q : Program} (i : r p p) (j : r q q) : r (conj p q) (conj p q) :=
  fire d .meet (by decide) [conj p q,p,q]
    ⟨fire d .left (by decide) [p,q] ⟨i,j⟩,fire d .right (by decide) [p,q] ⟨i,j⟩⟩

theorem fixed : Pairs.Induct alphabet r :=
  fun p f => fire d .fixed (by decide) [p,f]

theorem seed_truth {p : Program} (i : r p p) : r p (atom I I) := by
  have u : r (FixRespect.test B p L D) (FixRespect.test B p L D) :=
    form d (both d (pullback d i hd) (form d (pullback d (test d _ _) tl)))
  have k := fixed d p I (by rw [(B).right]; exact u)
  have e (x : Term) : comp (ap Y I) (code x) = code Term.bottom := constant x
  change r p (atom (comp (ap Y I) (code (Term.comp Formal.first Formal.first)))
    (comp (ap Y I) (code (Term.comp Formal.second Formal.first)))) at k
  rw [e,e] at k
  have j := specialize (first d) (fun h => pullback d h) (code .bottom) (code .bottom) (comp K I)
  erw [Frame.drop (U := Program)] at j
  exact fire d .trans (by decide) [p,atom (code .bottom) (code .bottom),atom I I] ⟨k,j⟩

theorem base : Closed Leibniz.base h := by
  intro k j ρ
  obtain ⟨l,i,rfl⟩ := List.mem_map.mp j
  by_cases a : l ∈ shared
  · exact d _ (.tail _ (.tail _ (List.mem_map_of_mem a))) _
  have e : l = .test ∨ l = .pull ∨ l = .identity := by
    cases l <;> first | decide | exact (a (by decide)).elim | exact (show False from (by revert i; decide)).elim
  rcases e with rfl | rfl | rfl
  · exact fun _ => test d hd tl
  · exact fun m => action d (PointBasis.fork (ρ 1) (ρ 2)) (ρ 0) m.1
  exact fun _ => seed_truth d (p := deny F) (form d (test d _ _))

end Single

end Hstar.Observation.Completion.Reflection
