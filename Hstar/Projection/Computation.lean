module

public import Hstar.Projection.Calculus
public import Hstar.Projection.Polynomial
import Hstar.Projection.Transfer

/-! # Short numerical observations from dependent derivations

Addition and multiplication are recursor terms. Internal induction relates
their values to the bounded graph tests of the numerical decoder.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
open Representation
variable {n : ℕ}

namespace Exp
def add (x y : Exp n) :=
  recur .nat nil y (lam nat (lam nat (succ (.var 0)))) x

def mul (x y : Exp n) :=
  recur .nat nil nil (lam nat (lam nat (add y.wk.wk (.var 0)))) x

def poly (x y : Exp n) : Poly → Exp n
  | .x => x
  | .y => y
  | .zero => nil
  | .succ p => succ (poly x y p)
  | .square p => mul (poly x y p) (poly x y p)
  | .twice p => add (poly x y p) (poly x y p)
  | .add p q => add (poly x y p) (poly x y q)
  | .mul p q => mul (poly x y p) (poly x y q)

end Exp

namespace Model
open Numerals (Plus Times Iter)
variable (M : Model)

def loop (z : M.A) (f : M.A → M.A) :=
  M.recur .nat M.nil z (M.lam M.nat (fun _ => M.lam M.nat f))

def add (x y : M.A) := M.loop y M.succ x
def mul (x y : M.A) := M.loop M.nil (M.add y) x

theorem label : M.e M.nil (M.labels .nat M.nil) := (M.pair_mem ..).mpr (.inl rfl)

theorem successor {x} (i : M.e x M.nat) : M.e (M.succ x) M.nat :=
  M.natural.1.2 _ M.label _ i

theorem iteration {z : M.A} {f : M.A → M.A} {p : Rel M.A}
    (i : M.e z M.nat) (j : M.ok (Graph f)) (r : M.ok (fun x y => Iter M.e p x z y))
    (k : ∀ x, M.e x M.nat → M.e (f x) M.nat ∧ p x (f x)) :
    ∀ x, M.e x M.nat → M.e (M.loop z f x) M.nat ∧ Iter M.e p x z (M.loop z f x) := by
  let s := M.lam M.nat (fun _ => M.lam M.nat f)
  have u : M.ok (Graph (M.loop z f)) :=
    (Exp.recur .nat .nil (.var 1) (.var 2) (.var 0)).named M (push z (push s Fin.elim0))
  refine M.induction M.natural (p := fun x =>
    M.e (M.loop z f x) M.nat ∧ Iter M.e p x z (M.loop z f x)) ?_ ?_ ?_
  · exact M.sets.meet (M.closed.atom u (g := fun _ => M.nat) (M.sets.point _) M.closed.mem)
      (M.closed.atom (f := id) M.sets.eq u r)
  · rw [loop,M.iota_nil]
    exact ⟨i,fun _ b _ => b _ M.empty⟩
  intro a ha x hx ih
  have h : M.loop z f (M.node .nat a x) = f (M.loop z f x) := by
    rw [loop,M.iota_node M.natural _ _ ha hx]
    change M.app (M.app s x) (M.loop z f x) = _
    unfold s
    rw [M.beta (f := fun _ => M.lam M.nat f) (M.sets.point _) hx,M.beta j ih.1]
    rfl
  rw [h]
  have t := k _ ih.1
  refine ⟨t.1,fun g b step => ?_⟩
  have q := M.succ_mem x
  exact step x ((q x).mpr (.inr rfl)) _ q _ _
    (ih.2 g b fun w m => step w ((q w).mpr (.inl m))) t.2

theorem add_ok {x y} (i : M.e x M.nat) (j : M.e y M.nat) :
    M.e (M.add x y) M.nat ∧ Plus M.e x y (M.add x y) := by
  have h : M.ok (Graph M.succ) :=
    (Exp.succ (.var 0)).named M Fin.elim0
  have r : M.ok (fun a b => Plus M.e a y b) :=
    M.closed.represents (Numerals.plus 0 2 1) (fun _ : Fin 1 => y)
  exact M.iteration j h r (fun _ k => ⟨M.successor k,M.succ_mem _⟩) x i

theorem mul_ok {x y} (i : M.e x M.nat) (j : M.e y M.nat) :
    M.e (M.mul x y) M.nat ∧ Times M.e x y (M.mul x y) := by
  have h : M.ok (Graph (M.add y)) :=
    (Exp.add (.var 1) (.var 0)).named M (fun _ : Fin 1 => y)
  have r : M.ok (fun a b => Iter M.e (Plus M.e y) a M.nil b) :=
    M.closed.represents (Numerals.iter 0 3 1 (Numerals.plus 7 1 0))
      (push y (push M.nil Fin.elim0))
  have l := M.iteration M.natural.1.1 h r (fun _ k => M.add_ok j k) x i
  exact ⟨l.1,M.nil,M.empty,l.2⟩

end Model


open Reflection.FirstOrder (Ops)
open Reflection.FirstOrder.Applying (Witness Data edge)
variable {A : Type} {o : Ops A} {z d : A} {w : Data o z}

def model (h : Witness o z) : Model := ⟨_,_,_,h.selection⟩

theorem sameNat (h : Witness o z) (r : Link o z d w) : (model h).nat = w :=
  Identity.same_least (model h).zfc (model h).numbers r.least

theorem decodes (h : Witness o z) (r : Link o z d (model h).nat) (l : Arithmetic.Laws o)
    (p : Poly) {a b : Exp n} {v : Env (model h) n}
    (i : (model h).e (a.run _ v) (model h).nat) (j : (model h).e (b.run _ v) (model h).nat) :
    let t := (Exp.poly a b p).run _ v
    (model h).e t (model h).nat ∧
      p.eval o (decode o d (a.run _ v)) (decode o d (b.run _ v)) = decode o d t := by
  let M := model h
  induction p with
  | x => exact ⟨i,rfl⟩
  | y => exact ⟨j,rfl⟩
  | zero => exact ⟨M.natural.1.1,((r.empty _ M.natural.1.1).mp M.empty).symm⟩
  | succ p u =>
    have t := M.successor u.1
    exact ⟨t,by rw [Poly.eval,u.2]; exact (r.step _ u.1 _ t).mp (M.succ_mem _)⟩
  | twice p u =>
    obtain ⟨t,g⟩ := M.add_ok u.1 u.1
    exact ⟨t,by
      rw [Poly.eval,u.2,(l.one (r.number _ u.1)).2.2.1]
      exact (r.plus _ u.1 _ u.1 _ t).mp g⟩
  | square p u =>
    obtain ⟨t,g⟩ := M.mul_ok u.1 u.1
    exact ⟨t,by rw [Poly.eval,u.2]; exact (r.times _ u.1 _ u.1 _ t).mp g⟩
  | add p q u v =>
    obtain ⟨t,g⟩ := M.add_ok u.1 v.1
    exact ⟨t,by rw [Poly.eval,u.2,v.2]; exact (r.plus _ u.1 _ v.1 _ t).mp g⟩
  | mul p q u v =>
    obtain ⟨t,g⟩ := M.mul_ok u.1 v.1
    exact ⟨t,by rw [Poly.eval,u.2,v.2]; exact (r.times _ u.1 _ v.1 _ t).mp g⟩

def numeric := (Ctx.root.ext .nat).ext .nat

def formula (p : Identity) : Exp 11 :=
  let a := Exp.poly (.var 1) (.var 0) p.lhs
  let b := Exp.poly (.var 1) (.var 0) p.rhs
  if p.equal then .eq a b else .all (.eq a b) .nil

theorem arithmetic (p : Identity) (proof : Derives numeric (proves (formula p))) :
    Arithmetic.Projects levels p.query := by
  apply p.project
  apply Identity.introduce
  intro B _ o l z d w h g r
  let M := model h
  obtain ⟨v,k⟩ := M.frame_exists g
  have same : M.nat = w := sameNat h r
  subst w
  apply (p.sentence_iff h r l).mpr
  intro x i y j
  obtain ⟨a,u,rfl⟩ := r.onto x i
  obtain ⟨b,t,rfl⟩ := r.onto y j
  let env := push b (push a v)
  have context : numeric.Good M env := ⟨⟨k,u⟩,t⟩
  have q := valid proof M env context
  have m := decodes h r l p.lhs (a := .var 1) (b := .var 0) (v := env) u t
  have n := decodes h r l p.rhs (a := .var 1) (b := .var 0) (v := env) u t
  change ¬p.bad o (decode o d ((Exp.var 1).run M env)) (decode o d ((Exp.var 0).run M env))
  unfold Identity.bad
  rw [m.2,n.2]
  unfold formula at q
  split at q
  · rename_i e
    rw [ite_eq_left e]
    exact fun ne => ne (congrArg (fun a => decode o d a) ((M.true_iff _).mp q))
  rename_i e
  rw [ite_eq_right e]
  intro eq
  exact M.empty _ (((M.true_iff _).mp q) M.nil ((M.true_iff _).mpr (r.inj _ m.1 _ n.1 eq)))

namespace Examples

def zeroLeft : Identity := ⟨true,.add .zero .y,.y⟩

theorem zeroLeftProof : Derives numeric (proves (formula zeroLeft)) := by
  have y : Derives numeric (.has (.var 0) (Exp.nat (n := 10)).wk) := .var
  exact .eqSymm (.eqIntro y (.symm (.iotaNil .nat .nil (.var 0)
    (.lam .nat (.lam .nat (.succ (.var 0)))))))

theorem zeroLeftReplay : Arithmetic.Projects levels zeroLeft.query :=
  arithmetic zeroLeft zeroLeftProof

theorem addComm (d : Derives numeric (proves (formula commutes))) :
    Arithmetic.Projects levels sums := arithmetic commutes d

theorem sqrtTwo (d : Derives numeric (proves (formula rootTwo))) :
    Arithmetic.Projects levels irrational := arithmetic rootTwo d

end Examples

end Hstar.Observation.Completion.Projection.CIC
